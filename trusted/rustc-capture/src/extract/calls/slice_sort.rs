// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `<[T]>::sort_unstable_by_key` with a closure that copies an integer out of
//! the element, such as `|x| *x`, `|x| x.0`, or `|&(k, _)| k`.
//!
//! The library sorts with unsafe code that the model cannot run, so the call
//! has a contract (`Trusted.MirSemantics.execSliceSortByKey`), which needs to
//! know the key. [`sort_key_path`] reads it off the MIR of the closure, which
//! the library runs for the keys that it compares:
//! "`sort::unstable::sort(self, &mut |a, b| f(a).lt(&f(b)));`".
//! https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/mod.rs#L3241-L3247

use std::collections::BTreeMap;

use rustc_middle::{
    mir,
    ty::{self, TyCtxt},
};
use rustc_span::def_id::DefId;

use super::{
    super::closures::closure_definition, Result, core_paths::core_def_path, current_aliasing_mode,
};
use crate::ir::AliasingMode;

#[cfg(test)]
mod tests;

/// The field path of the key when `def` is `<[T]>::sort_unstable_by_key`, and
/// `None` when it is another function or the program is not for the sequential
/// model, which alone has the contract. A key function that does more than copy
/// a field of the element is refused.
pub(in crate::extract) fn sort_key_path<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: DefId,
    generic_args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<Vec<usize>>> {
    if core_def_path(tcx, def).as_deref() != Some("core::slice::<impl [T]>::sort_unstable_by_key")
        || current_aliasing_mode() != AliasingMode::NoAliasingV2
    {
        return Ok(None);
    }
    let refuse = |why: &str| Err(format!("unsupported key of `sort_unstable_by_key`: {why}"));
    let args = generic_args.iter().map(|arg| arg.as_type()).collect::<Option<Vec<_>>>();
    let Some([_, key, key_fn]) = args.as_deref() else {
        return refuse("unexpected generic arguments");
    };
    if !key.is_integral() {
        return refuse("the key is not an integer");
    }
    let ty::Closure(closure, args) = *key_fn.kind() else {
        return refuse("the key function is not a closure");
    };
    if !args.as_closure().upvar_tys().is_empty() {
        return refuse("the closure captures variables");
    }
    let (closure, _) = closure_definition(tcx, closure)?;
    let steal = tcx.mir_drops_elaborated_and_const_checked(closure);
    let path = if steal.is_stolen() {
        // A query for the instances of generic functions has optimized it. This
        // adds and removes nothing here, because capture runs with
        // `-Zmir-opt-level=0`.
        copied_field(tcx.optimized_mir(closure))
    } else {
        copied_field(&steal.borrow())
    };
    match path {
        Some(path) => Ok(Some(path)),
        None => refuse("the closure does not just copy a field of the element"),
    }
}

/// The field path of the value that the closure `body` returns, if the closure
/// only copies it out of the place that its reference argument points to.
fn copied_field(body: &mir::Body<'_>) -> Option<Vec<usize>> {
    // The environment of the closure is `_1`. The parameters keep their values.
    let element = mir::Local::from_u32(2);
    let is_param = |local: mir::Local| (1..=body.arg_count).contains(&local.as_usize());
    let block = &body.basic_blocks[mir::START_BLOCK];
    if !matches!(block.terminator().kind, mir::TerminatorKind::Return) {
        return None;
    }
    // The field path of each local that holds a part of the element.
    let mut parts: BTreeMap<mir::Local, Vec<usize>> = BTreeMap::new();
    for stmt in &block.statements {
        let assign = match &stmt.kind {
            mir::StatementKind::Assign(assign) => assign,
            mir::StatementKind::StorageLive(_)
            | mir::StatementKind::StorageDead(_)
            | mir::StatementKind::Nop => continue,
            _ => return None,
        };
        let (dst, mir::Rvalue::Use(mir::Operand::Copy(src) | mir::Operand::Move(src), _)) =
            &**assign
        else {
            return None;
        };
        let (mut path, fields) = if src.local == element {
            let [mir::ProjectionElem::Deref, fields @ ..] = src.projection.as_slice() else {
                return None;
            };
            (Vec::new(), fields)
        } else {
            (parts.get(&src.local)?.clone(), src.projection.as_slice())
        };
        for field in fields {
            let mir::ProjectionElem::Field(index, _) = field else { return None };
            path.push(index.as_usize());
        }
        parts.insert(dst.as_local().filter(|&local| !is_param(local))?, path);
    }
    parts.remove(&mir::RETURN_PLACE)
}
