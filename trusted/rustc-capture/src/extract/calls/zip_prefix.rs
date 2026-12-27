// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Sequential support for counting a common prefix. Both inputs must
//! be shared byte slices. The only admitted chain is Iter.zip(&[u8])
//! followed by take_while and count, with no escaping cursor. In
//! particular, the predicate is a separately captured closure body.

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

fn byte_iter<'tcx>(tcx: TyCtxt<'tcx>, raw: ty::Ty<'tcx>) -> bool {
    let mode = current_aliasing_mode();
    (mode == ir::AliasingMode::TreeBorrowsV3
        || (mode == ir::AliasingMode::NoAliasingV2
            && ir::TargetLayout::current().pointer_bytes() == 8))
        && matches!(*raw.kind(), ty::Adt(adt, ga)
            if core_def_path(tcx, adt.did()).as_deref() == Some("core::slice::iter::Iter")
                && ga.types().next() == Some(tcx.types.u8))
}

pub(super) fn zip_args<'tcx>(tcx: TyCtxt<'tcx>, ga: ty::GenericArgsRef<'tcx>) -> bool {
    matches!(ga.as_slice(), [it, bytes] if
        it.as_type().is_some_and(|t| byte_iter(tcx, t)) &&
        bytes.as_type().is_some_and(|t| matches!(*t.kind(),
            ty::Ref(_, slice, rustc_ast::Mutability::Not)
                if matches!(*slice.kind(), ty::Slice(elem) if elem == tcx.types.u8))))
}

pub(super) fn byte_zip<'tcx>(tcx: TyCtxt<'tcx>, raw: ty::Ty<'tcx>) -> bool {
    matches!(*raw.kind(), ty::Adt(adt, ga)
        if core_def_path(tcx, adt.did()).as_deref() == Some("core::iter::adapters::zip::Zip")
            && ga.len() == 2 && ga.types().count() == 2 && ga.types().all(|t| byte_iter(tcx,t)))
}

fn input_ty<'tcx>(tcx: TyCtxt<'tcx>) -> ty::Ty<'tcx> {
    let shared = |t| ty::Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, t);
    let byte = shared(tcx.types.u8);
    shared(ty::Ty::new_tup(tcx, &[byte, byte]))
}

/// Check both the local declaration and the generics of take_while
/// with this same test. A ZST with drop glue is not a static callback.
pub(super) fn prefix_args<'tcx>(tcx: TyCtxt<'tcx>, ga: ty::GenericArgsRef<'tcx>) -> bool {
    let [zip, predicate] = ga.as_slice() else { return false };
    let Some(f) = predicate.as_type() else { return false };
    let ty::Closure(_, params) = *f.kind() else { return false };
    let params = params.as_closure();
    let sig = tcx.instantiate_bound_regions_with_erased(params.sig());
    zip.as_type().is_some_and(|t| byte_zip(tcx, t))
        && params.upvar_tys().is_empty()
        && matches!(
            params.kind_ty().to_opt_closure_kind(),
            Some(ty::ClosureKind::Fn | ty::ClosureKind::FnMut)
        )
        && closure_target(tcx, f).is_ok()
        && !f.needs_drop(tcx, TypingEnv::fully_monomorphized())
        && sig.inputs() == [ty::Ty::new_tup(tcx, &[input_ty(tcx)])]
        && sig.output() == tcx.types.bool
}

pub(in crate::extract) fn prefix_predicate<'tcx>(
    tcx: TyCtxt<'tcx>,
    raw: ty::Ty<'tcx>,
) -> Option<ty::Ty<'tcx>> {
    let ty::Adt(adt, ga) = *raw.kind() else { return None };
    (core_def_path(tcx, adt.did()).as_deref()
        == Some("core::iter::adapters::take_while::TakeWhile")
        && prefix_args(tcx, ga))
    .then(|| ga.type_at(1))
}

pub(in crate::extract) fn is_take_while<'tcx>(
    tcx: TyCtxt<'tcx>,
    decls: &mir::LocalDecls<'tcx>,
    func: &mir::Operand<'tcx>,
    args: &[Spanned<mir::Operand<'tcx>>],
    dst: ty::Ty<'tcx>,
) -> bool {
    let Some((_, ga, path)) = direct_core_call_callee(tcx, func) else { return false };
    let [it, f] = args else { return false };
    path == "core::iter::traits::iterator::Iterator::take_while"
        && prefix_args(tcx, ga)
        && it.node.ty(decls, tcx) == ga.type_at(0)
        && f.node.ty(decls, tcx) == ga.type_at(1)
        && prefix_predicate(tcx, dst) == Some(ga.type_at(1))
        && matches!(*dst.kind(), ty::Adt(_, out) if out == ga)
}

pub(in crate::extract) fn is_prefix_count<'tcx>(
    tcx: TyCtxt<'tcx>,
    decls: &mir::LocalDecls<'tcx>,
    func: &mir::Operand<'tcx>,
    args: &[Spanned<mir::Operand<'tcx>>],
) -> bool {
    let Some((_, ga, path)) = direct_core_call_callee(tcx, func) else { return false };
    let [arg] = args else { return false };
    let input = arg.node.ty(decls, tcx);
    path == "core::iter::traits::iterator::Iterator::count"
        && ga.len() == 1
        && ga[0].as_type() == Some(input)
        && prefix_predicate(tcx, input).is_some()
}

/// The specialized Zip iterator visits the pair at each increasing
/// index strictly below the shorter length. TakeWhile::fold uses
/// try_fold and stops at the first false predicate. The final count
/// is bounded by the shorter length, so its addition cannot overflow.
///
/// rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
/// library/core/src/iter/adapters/zip.rs:297-315
/// > let len = cmp::min(a.size(), b.size());
/// > self.a.__iterator_get_unchecked(i)
/// > self.b.__iterator_get_unchecked(i)
/// library/core/src/iter/adapters/take_while.rs:69-99
/// > if p(&x) {
/// >     ControlFlow::from_try(fold(acc, x))
/// >     ControlFlow::Break(try { acc })
/// library/core/src/iter/traits/iterator.rs:224-233,1258-1264
/// > const |accum, _elem| accum + 1,
/// > TakeWhile::new(self, predicate)
pub(super) fn prefix_count<'tcx>(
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
    if in_cleanup || !is_prefix_count(tcx, &body.local_decls, func, args) {
        return Ok(None);
    }
    if current_aliasing_mode() == ir::AliasingMode::NoAliasingV2
        && tcx.sess.panic_strategy().unwinds()
    {
        return Err("profile v2 prefix count requires panic=abort".into());
    }
    let (did, ga, _) = direct_core_call_callee(tcx, func).ok_or("missing Iterator::count")?;
    let instance = ty::Instance::try_resolve(tcx, env, did, ga)
        .map_err(|e| format!("resolving Iterator::count: {e:?}"))?;
    if !matches!(instance, Some(ty::Instance { def: ty::InstanceKind::Item(id), .. }) if id == did)
    {
        return Err("non-default Iterator::count".into());
    }
    let f = prefix_predicate(tcx, ga.type_at(0)).ok_or("missing TakeWhile predicate")?;
    let callee =
        static_callback(tcx, env, f, input_ty(tcx), tcx.types.bool, ty::ClosureKind::FnMut)?;
    Ok(Some(RawTerminator::LocalCallVia {
        via: ir::CallVia::PrefixCount,
        callee: super::callee_ref(instances, callee),
        args: vec![operand(tcx, env, &args[0].node)?],
        dst: local(destination)?,
        target: Some(exit.as_u32()),
        unwind: unwind_action(*unwind, "Iterator::count", mode)?,
    }))
}
