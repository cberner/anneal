// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Closed sysroot Option methods on indices and plain data.
//!
//! Record the sysroot call itself. Option::map and map_or also identify
//! the statically resolved FnOnce body, whose invocation is conditional.
//! The caller retains its original operands, destination and both edges.
//!
//! rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
//! library/core/src/option.rs:1035-1043,1090-1098,1157-1165
//! > Some(x) => x,
//! > None => default,
//! > None => T::default(),
//! > Some(x) => Some(f(x)),
//! > None => None,
//!
//! map_or also receives the already evaluated default. A capture-free
//! FnOnce and a u64 result have no drop effects in the skipped arm.
//! rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
//! library/core/src/option.rs:1221-1230
//! > F: [const] FnOnce(T) -> U + [const] Destruct,
//! > Some(t) => f(t),
//! > None => default,

use rustc_middle::{
    mir,
    ty::{self, TyCtxt, TypingEnv},
};
use rustc_span::Spanned;

use super::{
    RawTerminator, Result, UnwindMode, current_aliasing_mode, direct_core_call_callee, local,
    operand, unwind_action,
};
use crate::{
    extract::closures::{closure_target, mentions_closure, static_callback},
    ir,
};

fn index_type<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> bool {
    t == tcx.types.usize
        || matches!(*t.kind(), ty::Tuple(ts)
            if ts.len() == 2 && ts.iter().all(|x| x == tcx.types.usize))
}

/// Extracted IR also checks both field lists and both enum layouts.
/// Keep this precheck before admitting the callback as non-escaping.
fn plain_struct<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> bool {
    let env = TypingEnv::fully_monomorphized();
    matches!(*t.kind(), ty::Adt(adt, _) if adt.is_struct())
        && !t.has_unsafe_fields()
        && t.is_freeze(tcx, env)
        && t.is_unpin(tcx, env)
        && !t.needs_drop(tcx, env)
}

/// Capture the concrete FnOnce instance. Receivers remain subject to
/// edit_callback, including exact error, result, and environment types.
/// "Ok(t) => op(t)," and "if let Err(ref e) = self"
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/result.rs#L1488-L1497
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/result.rs#L1016-L1025
/// "mem::forget(mem::replace(self, Some(f())));"
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/option.rs#L1806-L1833
fn edit_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    decls: &mir::LocalDecls<'tcx>,
    func: &mir::Operand<'tcx>,
    args: &[Spanned<mir::Operand<'tcx>>],
) -> Option<(ir::CallVia, ty::Ty<'tcx>, ty::Ty<'tcx>)> {
    let [input, f] = args else { return None };
    let (_, ga, path) = direct_core_call_callee(tcx, func)?;
    let cb = f.node.ty(decls, tcx);
    let ty::Closure(_, params) = *cb.kind() else { return None };
    if current_aliasing_mode() == ir::AliasingMode::ConcurrentV2
        || mentions_closure(input.node.ty(decls, tcx))
        || ga.last()?.as_type()? != cb
        || params.as_closure().kind_ty().to_opt_closure_kind() != Some(ty::ClosureKind::FnOnce)
        || cb.needs_drop(tcx, TypingEnv::fully_monomorphized())
        || closure_target(tcx, cb).is_err()
    {
        return None;
    }
    let env = super::ty(tcx, cb).ok()?;
    let (via, tuple) = match path.as_str() {
        "core::result::Result::<T, E>::and_then"
            if ga.len() == 4 && ga[0].as_type()? == tcx.types.unit && env.is_edit_env() =>
        {
            (ir::CallVia::ResultAndThen, ty::Ty::new_tup(tcx, &[tcx.types.unit]))
        }
        "core::result::Result::<T, E>::inspect_err"
            if ga.len() == 3 && ga[0].as_type()? == tcx.types.bool && env.is_edit_env() =>
        {
            let r = ty::Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, ga[1].as_type()?);
            (ir::CallVia::ResultInspectErr, ty::Ty::new_tup(tcx, &[r]))
        }
        "core::option::Option::<T>::get_or_insert_with" if ga.len() == 2 && env.is_run_env() => {
            (ir::CallVia::OptionInsertWith, tcx.types.unit)
        }
        _ => return None,
    };
    let sig = tcx.instantiate_bound_regions_with_erased(params.as_closure().sig());
    (sig.inputs() == [tuple]).then_some((via, cb, tuple))
}

/// Check the same closed signature at the escape check and the call site.
/// The call site also checks the FnOnce adapter and captures its body.
pub(in crate::extract) fn is_static_option_map<'tcx>(
    tcx: TyCtxt<'tcx>,
    decls: &mir::LocalDecls<'tcx>,
    func: &mir::Operand<'tcx>,
    args: &[Spanned<mir::Operand<'tcx>>],
) -> bool {
    if edit_call(tcx, decls, func, args).is_some() {
        return true;
    }
    let mode = current_aliasing_mode();
    let Some((_, ga, path)) = direct_core_call_callee(tcx, func) else { return false };
    if path == "core::option::Option::<T>::is_none_or"
        && ga.len() == 2
        && mode != ir::AliasingMode::ConcurrentV2
        && let [input, f] = args
        && let Some(callback) = ga[1].as_type()
        && callback == f.node.ty(decls, tcx)
        && let ty::Closure(_, params) = *callback.kind()
    {
        let sig = tcx.instantiate_bound_regions_with_erased(params.as_closure().sig());
        return !mentions_closure(input.node.ty(decls, tcx))
            && ga[0].as_type().is_some_and(|t| {
                matches!(*t.kind(),
                ty::Ref(_, pt, rustc_ast::Mutability::Not) if
                    (super::ty(tcx, pt).is_ok_and(|p| p.is_leaf_cursor())
                        && params.as_closure().upvar_tys().is_empty())
                    || (pt == tcx.types.usize && super::ty(tcx, callback).is_ok_and(|t| t.is_gap_env())
                        && params.as_closure().kind_ty().to_opt_closure_kind() == Some(ty::ClosureKind::FnOnce)))
            })
            && sig.output() == tcx.types.bool
            && closure_target(tcx, callback).is_ok();
    }
    if ga.len() != 3 {
        return false;
    }
    let (Some(src), Some(dst), Some(callback)) =
        (ga[0].as_type(), ga[1].as_type(), ga[2].as_type())
    else {
        return false;
    };
    let lease_map = path == "core::option::Option::<T>::map"
        && src == tcx.types.usize
        && crate::extract::ty(tcx, callback).is_ok_and(|t| t.is_lease_mapper())
        && crate::extract::ty(tcx, dst).is_ok_and(|t| t.is_lease_guard());
    let (input, f) = match (path.as_str(), args) {
        // "Included(x) => Included(f(x))" and "Excluded(x) => Excluded(f(x))".
        // "Unbounded => Unbounded" drops only a captureless closure.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ops/range.rs#L751-L757
        ("core::ops::range::Bound::<T>::map", [input, f])
            if mode != ir::AliasingMode::ConcurrentV2
                && tcx.sess.panic_strategy() == rustc_target::spec::PanicStrategy::Abort
                && super::ty(tcx, src).is_ok_and(|t| t.is_bound_key_ref())
                && super::ty(tcx, dst).is_ok_and(|t| t.is_byte_vec())
                && matches!(*callback.kind(), ty::Closure(_, p)
                    if p.as_closure().kind_ty().to_opt_closure_kind()
                        == Some(ty::ClosureKind::Fn)) =>
        {
            (input, f)
        }
        ("core::option::Option::<T>::map", [input, f])
            if mode != ir::AliasingMode::ConcurrentV2
                && (lease_map
                    || (index_type(tcx, src)
                        && index_type(tcx, dst)
                        && (mode == ir::AliasingMode::TreeBorrowsV3
                            || dst == tcx.types.usize))
                    || (plain_struct(tcx, src) && plain_struct(tcx, dst))) =>
        {
            (input, f)
        }
        ("core::option::Option::<T>::map_or", [input, fallback, f])
            if mode != ir::AliasingMode::ConcurrentV2
                && dst == tcx.types.u64
                && fallback.node.ty(decls, tcx) == dst
                && plain_struct(tcx, src) =>
        {
            (input, f)
        }
        _ => return false,
    };
    !mentions_closure(input.node.ty(decls, tcx))
        && callback == f.node.ty(decls, tcx)
        && matches!(*callback.kind(), ty::Closure(_, args)
            if (lease_map || args.as_closure().upvar_tys().is_empty())
            && closure_target(tcx, callback).is_ok())
}

/// Authenticate the zero-valued primitive default and, for a pair,
/// the core implementation that applies it to each field.
fn check_index_default<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    t: ty::Ty<'tcx>,
) -> Result<()> {
    let def =
        tcx.get_diagnostic_item(rustc_span::sym::default_fn).ok_or("missing Default::default")?;
    super::try_verify_sysroot_default_call(tcx, env, def, tcx.mk_args(&[tcx.types.usize.into()]))?
        .ok_or("unverified usize default")?;
    if t == tcx.types.usize {
        return Ok(());
    }
    let instance = ty::Instance::try_resolve(tcx, env, def, tcx.mk_args(&[t.into()]))
        .map_err(|e| format!("resolving tuple default: {e:?}"))?
        .ok_or("unresolved tuple default")?;
    if !matches!(instance.def, ty::InstanceKind::Item(id)
        if id.krate == def.krate && tcx.associated_item(id).trait_item_def_id() == Some(def))
    {
        return Err("non-core tuple default".into());
    }
    Ok(())
}

/// "if self { Some(f()) } else { None }". Reject an FnOnce adapter,
/// an environment with a destructor, and a callback with arguments.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/bool.rs#L65-L67
pub(in crate::extract) fn is_guard_then<'tcx>(
    tcx: TyCtxt<'tcx>,
    decls: &mir::LocalDecls<'tcx>,
    func: &mir::Operand<'tcx>,
    args: &[Spanned<mir::Operand<'tcx>>],
) -> bool {
    let Some((_, ga, path)) = direct_core_call_callee(tcx, func) else { return false };
    let [flag, f] = args else { return false };
    if current_aliasing_mode() == ir::AliasingMode::ConcurrentV2
        || path != "core::bool::<impl bool>::then"
        || ga.len() != 2
        || flag.node.ty(decls, tcx) != tcx.types.bool
    {
        return false;
    }
    let callback = f.node.ty(decls, tcx);
    let ty::Closure(_, params) = *callback.kind() else { return false };
    let sig = tcx.instantiate_bound_regions_with_erased(params.as_closure().sig());
    params.as_closure().kind_ty().to_opt_closure_kind() == Some(ty::ClosureKind::FnOnce)
        && ga[0].as_type() == Some(sig.output())
        && ga[1].as_type() == Some(callback)
        && sig.inputs() == [tcx.types.unit]
        && !callback.needs_drop(tcx, TypingEnv::fully_monomorphized())
        && closure_target(tcx, callback).is_ok()
}

pub(super) fn option_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    caller: &mir::Body<'tcx>,
    term: &mir::TerminatorKind<'tcx>,
    in_cleanup: bool,
    mode: UnwindMode<'_>,
    instances: &mut Vec<ty::Instance<'tcx>>,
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
    let edit = edit_call(tcx, &caller.local_decls, func, args);
    let then = is_guard_then(tcx, &caller.local_decls, func, args);
    let some = path == "core::result::Result::<T, E>::map";
    match path.as_str() {
        _ if some && ga.len() == 4 => {}
        _ if then || edit.is_some() => {}
        "core::option::Option::<T>::is_none_or"
        | "core::option::Option::<T>::map"
        | "core::option::Option::<T>::map_or"
        | "core::ops::range::Bound::<T>::map"
            if is_static_option_map(tcx, &caller.local_decls, func, args) => {}
        "core::option::Option::<T>::unwrap_or" | "core::option::Option::<T>::unwrap_or_default"
            if ga.len() == 1 && ga[0].as_type().is_some_and(|t| index_type(tcx, t)) => {}
        _ => return Ok(None),
    }
    let unwind = unwind_action(*unwind, "Option call", mode)?;
    let dst = local(destination)?;
    let instance = ty::Instance::try_resolve(tcx, env, did, ga)
        .map_err(|e| format!("resolving {path}: {e:?}"))?
        .ok_or_else(|| format!("unresolved {path}"))?;
    if !matches!(instance.def, ty::InstanceKind::Item(d) if d == did) || !tcx.is_mir_available(did)
    {
        return Err(format!("unexpected sysroot instance for {path}"));
    }
    if some {
        // "Ok(t) => Ok(op(t))," and "Err(e) => Err(e),". Authenticate
        // the Option constructor itself, including the generic argument.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/result.rs#L831-L839
        let [src, mapper] = args.as_ref() else { return Err("expected two arguments".into()) };
        let mir::Operand::Constant(f) = &mapper.node else {
            return Err("expected Some constructor".into());
        };
        let mir::Const::Val(mir::ConstValue::ZeroSized, fun) = f.const_ else {
            return Err("expected zero-sized Some constructor".into());
        };
        let ty::FnDef(ctor, params) = *fun.kind() else {
            return Err("expected Some function item".into());
        };
        if !matches!(tcx.def_kind(ctor), rustc_hir::def::DefKind::Ctor(..))
            || !tcx.is_lang_item(tcx.parent(ctor), rustc_hir::LangItem::OptionSome)
            || params.len() != 1
            || params[0] != ga[0]
            || ga[3].as_type() != Some(fun)
            || !super::ty(tcx, params.type_at(0))?.is_leaf_cursor()
        {
            return Err("expected Result::map(Some) over a positioned leaf".into());
        }
        return Ok(Some(RawTerminator::Resolved(ir::Terminator::CoreCall {
            op: ir::CoreCallOp::ResultMapSome,
            args: vec![operand(tcx, env, &src.node)?],
            dst: ir::Place { local: dst, projection: vec![] },
            target: Some(exit.as_u32()),
            unwind,
        })));
    }
    let args = args.iter().map(|a| operand(tcx, env, &a.node)).collect::<Result<_>>()?;
    let target = Some(exit.as_u32());
    if let Some((via, cb, tuple)) = edit {
        let callee = crate::extract::closures::resolve_callback(
            tcx,
            env,
            cb,
            tuple,
            ty::ClosureKind::FnOnce,
        )?;
        return Ok(Some(RawTerminator::LocalCallVia {
            via,
            callee: super::callee_ref(instances, callee),
            args,
            dst,
            target,
            unwind,
        }));
    }
    if then {
        let callee = crate::extract::closures::resolve_callback(
            tcx,
            env,
            ga.type_at(1),
            tcx.types.unit,
            ty::ClosureKind::FnOnce,
        )?;
        return Ok(Some(RawTerminator::LocalCallVia {
            via: ir::CallVia::BoolThen,
            callee: super::callee_ref(instances, callee),
            args,
            dst,
            target,
            unwind,
        }));
    }
    if path.ends_with("::is_none_or") {
        // "None => true," and "Some(x) => f(x),". Resolve the real
        // callback for a shared leaf or for a borrowed removal index
        // with the checked gap environment.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/option.rs#L707-L712
        let callee = static_callback(
            tcx,
            env,
            ga.type_at(1),
            ga.type_at(0),
            tcx.types.bool,
            ty::ClosureKind::FnOnce,
        )?;
        return Ok(Some(RawTerminator::LocalCallVia {
            via: ir::CallVia::OptionNoneOr,
            callee: super::callee_ref(instances, callee),
            args,
            dst,
            target,
            unwind,
        }));
    }
    let map_or = path.ends_with("::map_or");
    if map_or || path.ends_with("::map") {
        let callee = static_callback(
            tcx,
            env,
            ga.type_at(2),
            ga.type_at(0),
            ga.type_at(1),
            ty::ClosureKind::FnOnce,
        )?;
        return Ok(Some(RawTerminator::LocalCallVia {
            via: if map_or {
                ir::CallVia::OptionMapOr
            } else if path == "core::ops::range::Bound::<T>::map" {
                ir::CallVia::BoundMap
            } else {
                ir::CallVia::OptionMap
            },
            callee: super::callee_ref(instances, callee),
            args,
            dst,
            target,
            unwind,
        }));
    }
    let use_default = path.ends_with("::unwrap_or_default");
    if use_default {
        check_index_default(tcx, env, ga.type_at(0))?;
    }
    Ok(Some(RawTerminator::Resolved(ir::Terminator::CoreCall {
        op: ir::CoreCallOp::OptionFallback { use_default },
        args,
        dst: ir::Place { local: dst, projection: vec![] },
        target,
        unwind,
    })))
}
