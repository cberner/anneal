// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Capture the default usize sum over a borrowed byte-Cow iterator,
//! bounded by Take and mapped by a capture-free FnMut. The caller
//! retains its MIR call and the callback remains a separate body.

use rustc_middle::{
    mir,
    ty::{TyCtxt, TypingEnv},
};
use rustc_span::Spanned;

use super::{
    RawTerminator, Result, UnwindMode, core_def_path, current_aliasing_mode,
    direct_core_call_callee, local, operand, ty, unwind_action,
};
use crate::{
    extract::closures::{closure_target, static_callback},
    ir,
};

/// Require the exact Iter -> Take -> Map chain. The representation
/// retains the slice and limit. The mapper is a drop-free ZST selected
/// by its closure type, which is also part of the Map cursor's identity.
pub(super) fn cow_iter<'tcx>(tcx: TyCtxt<'tcx>, raw: ty::Ty<'tcx>) -> Option<ty::Ty<'tcx>> {
    let ty::Adt(adt, args) = *raw.kind() else { return None };
    let elem = args.types().next()?;
    (current_aliasing_mode() == ir::AliasingMode::TreeBorrowsV3
        && core_def_path(tcx, adt.did()).as_deref() == Some("core::slice::iter::Iter")
        && matches!(*elem.kind(), ty::Adt(e, _)
            if super::core_or_alloc_def_path(tcx, e.did()).as_deref() == Some("alloc::borrow::Cow"))
        && ty(tcx, elem).is_ok_and(|e| e.is_byte_cow()))
    .then_some(elem)
}

pub(super) fn cow_take<'tcx>(tcx: TyCtxt<'tcx>, raw: ty::Ty<'tcx>) -> Option<ty::Ty<'tcx>> {
    let ty::Adt(adt, args) = *raw.kind() else { return None };
    if core_def_path(tcx, adt.did()).as_deref() != Some("core::iter::adapters::take::Take") {
        return None;
    }
    cow_iter(tcx, args.types().next()?)
}

fn static_mapper<'tcx>(tcx: TyCtxt<'tcx>, raw: ty::Ty<'tcx>, elem: ty::Ty<'tcx>) -> bool {
    let ty::Closure(_, params) = *raw.kind() else { return false };
    let params = params.as_closure();
    let input = ty::Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, elem);
    let sig = tcx.instantiate_bound_regions_with_erased(params.sig());
    params.upvar_tys().is_empty()
        && closure_target(tcx, raw).is_ok()
        && matches!(
            params.kind_ty().to_opt_closure_kind(),
            Some(ty::ClosureKind::Fn | ty::ClosureKind::FnMut)
        )
        && sig.inputs() == [ty::Ty::new_tup(tcx, &[input])]
        && sig.output() == tcx.types.usize
}

pub(in crate::extract) fn cow_map<'tcx>(
    tcx: TyCtxt<'tcx>,
    raw: ty::Ty<'tcx>,
) -> Option<(ty::Ty<'tcx>, ty::Ty<'tcx>)> {
    let ty::Adt(adt, args) = *raw.kind() else { return None };
    if core_def_path(tcx, adt.did()).as_deref() != Some("core::iter::adapters::map::Map") {
        return None;
    }
    let elem = cow_take(tcx, args.type_at(0))?;
    let f = args.type_at(1);
    static_mapper(tcx, f, elem).then_some((elem, f))
}

pub(super) fn map_args<'tcx>(tcx: TyCtxt<'tcx>, args: ty::GenericArgsRef<'tcx>) -> bool {
    matches!(args.as_slice(), [take, out, f]
        if out.as_type() == Some(tcx.types.usize) &&
            take.as_type().and_then(|t| cow_take(tcx, t)).is_some_and(|elem|
                f.as_type().is_some_and(|callback| static_mapper(tcx, callback, elem))))
}

pub(in crate::extract) fn is_mapped_sum<'tcx>(
    tcx: TyCtxt<'tcx>,
    decls: &mir::LocalDecls<'tcx>,
    func: &mir::Operand<'tcx>,
    args: &[Spanned<mir::Operand<'tcx>>],
) -> bool {
    let Some((_, ga, path)) = direct_core_call_callee(tcx, func) else { return false };
    let [arg] = args else { return false };
    let input = arg.node.ty(decls, tcx);
    path == "core::iter::traits::iterator::Iterator::sum"
        && ga.len() == 2
        && ga[0].as_type() == Some(input)
        && ga[1].as_type() == Some(tcx.types.usize)
        && cow_map(tcx, input).is_some()
}

pub(in crate::extract) fn is_cow_map_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    decls: &mir::LocalDecls<'tcx>,
    func: &mir::Operand<'tcx>,
    args: &[Spanned<mir::Operand<'tcx>>],
    dst: ty::Ty<'tcx>,
) -> bool {
    let Some((_, ga, path)) = direct_core_call_callee(tcx, func) else { return false };
    let [it, f] = args else { return false };
    path == "core::iter::traits::iterator::Iterator::map"
        && map_args(tcx, ga)
        && it.node.ty(decls, tcx) == ga.type_at(0)
        && f.node.ty(decls, tcx) == ga.type_at(2)
        && cow_map(tcx, dst) == cow_take(tcx, ga.type_at(0)).map(|e| (e, ga.type_at(2)))
}

/// Follow the specialized Take::spec_fold on slice Iter. Each index
/// below min(limit, len) is visited exactly once in increasing order.
/// CallVia::MappedSum invokes the actual mapper before each addition
/// and inherits overflow checks from the captured program.
///
/// rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
/// library/core/src/iter/traits/accum.rs:51-57
/// > iter.fold(
/// >     $zero,
/// >     #[rustc_inherit_overflow_checks]
/// >     |a, b| a + b,
/// iter/adapters/map.rs:84-89,124-129
/// > move |acc, elt| g(acc, f(elt))
/// > self.iter.fold(init, map_fold(self.f, g))
/// slice/iter.rs:2987
/// > unsafe impl<'a, T> TrustedRandomAccess for Iter<'a, T> {}
/// iter/adapters/take.rs:293-308
/// > let end = self.n.min(self.iter.size());
/// > for i in 0..end {
/// >     let val = unsafe { self.iter.__iterator_get_unchecked(i) };
/// >     acc = f(acc, val);
pub(super) fn mapped_sum<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
    term: &mir::TerminatorKind<'tcx>,
    in_cleanup: bool,
    mode: UnwindMode<'_>,
    instances: &mut Vec<ty::Instance<'tcx>>,
) -> Result<Option<RawTerminator>> {
    let mir::TerminatorKind::Call { func, args, destination, target: Some(exit), unwind, .. } =
        term
    else {
        return Ok(None);
    };
    if in_cleanup || !is_mapped_sum(tcx, &body.local_decls, func, args) {
        return Ok(None);
    }
    let (did, ga, _) = direct_core_call_callee(tcx, func).ok_or("missing Iterator::sum")?;
    let instance = ty::Instance::try_resolve(tcx, env, did, ga)
        .map_err(|e| format!("resolving Iterator::sum: {e:?}"))?;
    if !matches!(instance, Some(ty::Instance { def: ty::InstanceKind::Item(id), .. }) if id == did)
    {
        return Err("non-default Iterator::sum".into());
    }
    let (elem, callback) = cow_map(tcx, ga.type_at(0)).ok_or("missing Cow mapper")?;
    let item = ty::Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, elem);
    let callee =
        static_callback(tcx, env, callback, item, tcx.types.usize, ty::ClosureKind::FnMut)?;
    Ok(Some(RawTerminator::LocalCallVia {
        via: ir::CallVia::MappedSum,
        callee: super::callee_ref(instances, callee),
        args: vec![operand(tcx, env, &args[0].node)?],
        dst: local(destination)?,
        target: Some(exit.as_u32()),
        unwind: unwind_action(*unwind, "Iterator::sum", mode)?,
    }))
}
