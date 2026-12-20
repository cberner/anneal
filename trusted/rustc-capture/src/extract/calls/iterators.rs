// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use rustc_middle::ty::{self, TyCtxt, TypingEnv};
use rustc_span::def_id::DefId;

use super::{Result, current_aliasing_mode};
use crate::ir::{AliasingMode, CoreCallOp};
use crate::mir_shared::{CoreRange, core_def_path, core_range};

pub(in crate::extract) fn is_usize_range<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> bool {
    matches!(*t.kind(), ty::Adt(adt, args)
        if matches!(core_range(tcx, adt.did()), Some(CoreRange::Range | CoreRange::Inclusive))
        && args.len() == 1 && args[0].as_type() == Some(tcx.types.usize))
}

/// Restrict the Iterator blanket impl ("impl<I: Iterator> IntoIterator for I")
/// to closed sysroot types with primitive Step and no local dispatch. The
/// implicit next_back in Rev ("self.iter.next_back()") is covered by the
/// same test on the inner type.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/iter/traits/collect.rs#L319-L332
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/iter/adapters/rev.rs#L34-L44
pub(in crate::extract) fn iterator_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    def: DefId,
    args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<CoreCallOp>> {
    if current_aliasing_mode() != AliasingMode::NoAliasingV2 {
        return Ok(None);
    }
    let Some(path) = core_def_path(tcx, def) else { return Ok(None) };
    let [arg] = args.as_slice() else { return Ok(None) };
    let Some(t) = arg.as_type() else { return Ok(None) };
    let range = is_usize_range(tcx, t);
    let rev = matches!(*t.kind(), ty::Adt(adt, params)
        if core_def_path(tcx, adt.did()).as_deref() == Some("core::iter::adapters::rev::Rev")
        && params.len() == 1 && params[0].as_type().is_some_and(|x| is_usize_range(tcx, x)));
    let op = match path.as_str() {
        "core::ops::range::RangeInclusive::<Idx>::new" if t == tcx.types.usize => {
            CoreCallOp::RangeInclusiveNew
        }
        "core::iter::traits::iterator::Iterator::rev" if range => CoreCallOp::RangeRev,
        "core::iter::traits::collect::IntoIterator::into_iter" if range || rev => {
            CoreCallOp::RangeIntoIter
        }
        "core::iter::traits::iterator::Iterator::next" if range || rev => CoreCallOp::RangeNext,
        _ => return Ok(None),
    };
    let inst = ty::Instance::try_resolve(tcx, env, def, args)
        .map_err(|err| format!("failed to resolve iterator call: {err:?}"))?
        .ok_or_else(|| format!("unresolved iterator call: {path}"))?;
    if !matches!(inst.def, ty::InstanceKind::Item(d) if core_def_path(tcx,d).is_some()) {
        return Err(format!("non-core iterator impl: {path}"));
    }
    Ok(Some(op))
}
