// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The pinned Iterator::all loop for a private Windows<usize> cursor.
//!
//! Windows uses both trait defaults. The only live state in the fold is
//! the cursor. The accumulator is (), and the noncapturing predicate's
//! environment is a drop-free ZST. Keep the actual local predicate call,
//! the mutable cursor across calls, and the early exit on false.
//!
//! rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
//! library/core/src/iter/traits/iterator.rs:2486-2497,2831-2843
//! > while let Some(x) = self.next() {
//! >     accum = f(accum, x)?;
//! > if f(x) { ControlFlow::Continue(()) } else { ControlFlow::Break(()) }
//! > self.try_fold((), check(f)) == ControlFlow::Continue(())
//! library/core/src/slice/iter.rs:1350-1411
//! > impl<'a, T> Iterator for Windows<'a, T> {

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

/// Use the same check at the closure escape check, the cursor use check
/// and capture. Never grant this exception to user iterators.
pub(in crate::extract) fn is_windows_all<'tcx>(
    tcx: TyCtxt<'tcx>,
    decls: &mir::LocalDecls<'tcx>,
    func: &mir::Operand<'tcx>,
    args: &[Spanned<mir::Operand<'tcx>>],
) -> bool {
    if current_aliasing_mode() == ir::AliasingMode::ConcurrentV2 {
        return false;
    }
    let Some((_, ga, path)) = direct_core_call_callee(tcx, func) else { return false };
    let [it, f] = args else { return false };
    if path != "core::iter::traits::iterator::Iterator::all" || ga.len() != 2 {
        return false;
    }
    let ty::Ref(_, self_ty, rustc_ast::Mutability::Mut) = *it.node.ty(decls, tcx).kind() else {
        return false;
    };
    let callback = f.node.ty(decls, tcx);
    ga[0].as_type() == Some(self_ty)
        && ga[1].as_type() == Some(callback)
        && matches!(*self_ty.kind(), ty::Adt(adt, args)
            if core_def_path(tcx, adt.did()).as_deref() == Some("core::slice::iter::Windows")
                && args.types().next() == Some(tcx.types.usize))
        && matches!(*callback.kind(), ty::Closure(_, args)
            if args.as_closure().upvar_tys().is_empty()
                && closure_target(tcx, callback).is_ok())
}

pub(super) fn windows_all<'tcx>(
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
    if in_cleanup || !is_windows_all(tcx, &body.local_decls, func, args) {
        return Ok(None);
    }
    if current_aliasing_mode() == ir::AliasingMode::NoAliasingV2
        && tcx.sess.panic_strategy().unwinds()
    {
        return Err("profile v2 Windows::all requires panic=abort".into());
    }
    let (did, ga, _) = direct_core_call_callee(tcx, func).ok_or("missing Iterator::all")?;
    let instance = ty::Instance::try_resolve(tcx, env, did, ga)
        .map_err(|e| format!("resolving Iterator::all: {e:?}"))?;
    if !matches!(instance, Some(ty::Instance { def: ty::InstanceKind::Item(id), .. }) if id == did)
    {
        return Err("non-default Iterator::all".into());
    }
    let dst = local(destination)?;
    let unwind = unwind_action(*unwind, "Iterator::all", mode)?;
    let item =
        ty::Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, ty::Ty::new_slice(tcx, tcx.types.usize));
    let callee =
        static_callback(tcx, env, ga.type_at(1), item, tcx.types.bool, ty::ClosureKind::FnMut)?;
    Ok(Some(RawTerminator::LocalCallVia {
        via: ir::CallVia::WindowsAll,
        callee: super::callee_ref(instances, callee),
        args: args.iter().map(|a| operand(tcx, env, &a.node)).collect::<Result<_>>()?,
        dst,
        target: Some(exit.as_u32()),
        unwind,
    }))
}
