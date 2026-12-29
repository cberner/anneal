// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Bound::map for borrowed byte buffers.
//!
//! The zero-sized callback operand must be precisely the sysroot
//! Vec::<u8, Global>::as_slice function item. A closure, function pointer,
//! method with a similar name or runtime operand is never elided. The IR
//! operation keeps the original bound operand, destination and edges.
//!
//! rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
//! library/core/src/ops/range.rs:751-757
//! > Unbounded => Unbounded,
//! > Included(x) => Included(f(x)),
//! > Excluded(x) => Excluded(f(x)),
//!
//! library/alloc/src/vec/mod.rs:1854-1873
//! > pub const fn as_slice(&self) -> &[T] {

use rustc_middle::{
    mir,
    ty::{self, TyCtxt, TypingEnv},
};

use super::{
    RawTerminator, Result, UnwindMode, core_or_alloc_def_path, current_aliasing_mode,
    direct_core_call_callee, local, operand, unwind_action,
};
use crate::ir;

pub(in crate::extract) fn map_bytes<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    term: &mir::TerminatorKind<'tcx>,
    in_cleanup: bool,
    mode: UnwindMode<'_>,
) -> Result<Option<RawTerminator>> {
    if current_aliasing_mode() == ir::AliasingMode::ConcurrentV2 || in_cleanup {
        return Ok(None);
    }
    let mir::TerminatorKind::Call { func, args, destination, target: Some(exit), unwind, .. } =
        term
    else {
        return Ok(None);
    };
    let Some((did, ga, path)) = direct_core_call_callee(tcx, func) else { return Ok(None) };
    if path != "core::ops::range::Bound::<T>::map" {
        return Ok(None);
    }
    // The static closure case captures the mapper as a separate body.
    if matches!(ga.get(2).and_then(|a| a.as_type()).map(|t| t.kind()), Some(ty::Closure(..))) {
        return Ok(None);
    }
    let [input, function] = args.as_ref() else {
        return Err("Bound::map expects a bound and a mapper".into());
    };
    let mir::Operand::Constant(f) = &function.node else {
        return Err("expected a constant function item for Bound::map".into());
    };
    let mir::Const::Val(mir::ConstValue::ZeroSized, callback_ty) = f.const_ else {
        return Err("expected a zero-sized function item for Bound::map".into());
    };
    let ty::FnDef(callback, params) = *callback_ty.kind() else {
        return Err("expected a function item for Bound::map".into());
    };
    let mapper = core_or_alloc_def_path(tcx, callback);
    if !matches!(mapper.as_deref(), Some("alloc::vec::Vec::<T, A>::as_slice")) {
        return Err("expected Vec::as_slice as the Bound::map mapper".into());
    }
    if ga.len() != 3
        || ga[2].as_type() != Some(callback_ty)
        || params.len() != 2
        || params[0].as_type() != Some(tcx.types.u8)
        || !params[1].as_type().is_some_and(|a| super::is_global_allocator(tcx, a))
    {
        return Err(format!("unsupported Bound::map function item {callback_ty:?}"));
    }
    let (Some(src), Some(dst)) = (ga[0].as_type(), ga[1].as_type()) else {
        return Err("expected Bound::map types".into());
    };
    if !matches!(super::ty(tcx, src)?, ir::Ty::Ref { mutability: ir::Mutability::Shared, pointee }
        if pointee.is_byte_vec())
        || !super::ty(tcx, dst)?.is_shared_bytes()
    {
        return Err("expected a map from &Vec<u8> to &[u8]".into());
    }
    for (item, substitutions) in [(did, ga), (callback, params)] {
        let resolved = ty::Instance::try_resolve(tcx, env, item, substitutions)
            .map_err(|e| format!("resolving {path}: {e:?}"))?
            .ok_or_else(|| format!("unresolved {path}"))?;
        if !matches!(resolved.def, ty::InstanceKind::Item(d) if d == item)
            || !tcx.is_mir_available(item)
        {
            return Err(format!("unexpected sysroot instance for {path}"));
        }
    }
    Ok(Some(RawTerminator::Resolved(ir::Terminator::CoreCall {
        op: ir::CoreCallOp::BoundMapBytes,
        args: vec![operand(tcx, env, &input.node)?],
        dst: ir::Place { local: local(destination)?, projection: vec![] },
        target: Some(exit.as_u32()),
        unwind: unwind_action(*unwind, "Bound::map", mode)?,
    })))
}
