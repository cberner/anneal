// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Verification of sysroot `core` lossless integer `From` conversions, and of
//! the `Into` blanket impl that forwards to them, against the sysroot MIR.

use rustc_abi::ExternAbi;
use rustc_middle::mir;
use rustc_middle::ty::{self, TyCtxt, TypingEnv};
use rustc_span::def_id::DefId;

use crate::extract::types::int_ty;
use crate::extract::{Result, codegen_attrs_for_def};
use crate::ir::{self, IntTy};

use super::{check_call_source, sysroot_core_crate};

/// Recognize and verify a lossless integer conversion call,
/// `<$large as core::convert::From<$small>>::from` or
/// `<$small as core::convert::Into<$large>>::into`, and return
/// [`ir::CoreCallOp::IntFrom`] for it.
///
/// The call must name the trait method of `LangItem::From` or of the `Into`
/// diagnostic item, both in the authenticated sysroot `core`, with primitive
/// integer `Self` and trait argument types that
/// [`IntTy::lossless_from_admitted`] lists. Any other call returns `Ok(None)`
/// and is classified by the rest of [`super::core_call_op`]; in particular
/// the reflexive `impl<T> From<T> for T`, `From<bool>`, `From<char>`, float,
/// and `NonZero` conversions stay refused there.
///
/// `library/core/src/convert/mod.rs:446-455,578-593`, `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`:
///
/// > #[rustc_diagnostic_item = "Into"]
/// > ...
/// > pub const trait Into<T>: Sized {
/// >     /// Converts this type into the (usually inferred) input type.
/// >     #[must_use]
/// >     #[stable(feature = "rust1", since = "1.0.0")]
/// >     fn into(self) -> T;
/// > }
/// > ...
/// > #[rustc_diagnostic_item = "From"]
/// > #[lang = "From"]
/// > ...
/// > pub const trait From<T>: Sized {
/// >     /// Converts to this type from the input type.
/// >     #[rustc_diagnostic_item = "from_fn"]
/// >     #[must_use]
/// >     #[stable(feature = "rust1", since = "1.0.0")]
/// >     fn from(value: T) -> Self;
/// > }
///
/// A `From` call must resolve to the `impl_from!` impl
/// ([`verify_sysroot_int_from_impl`]). An `Into` call must resolve to the
/// blanket impl, whose body must forward to that same `From` impl
/// ([`verify_sysroot_blanket_forwarding`]). The blanket impl is
/// `#[track_caller]`, which `codegen_attrs_for_def` admits here: the caller
/// location is an implicit ABI parameter that only a `caller_location` call
/// can read, and the verified body contains none.
///
/// Neither call can dispatch into a crate-local impl, so the op keeps the
/// `--exclude-trait` disjointness invariant of [`super::core_call_op`]: every
/// impl that runs is resolved here and required to be in sysroot `core`.
pub(in crate::extract) fn try_verify_sysroot_int_from_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def_id: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<ir::CoreCallOp>> {
    let Some(core_crate) = sysroot_core_crate(tcx) else {
        return Ok(None);
    };
    let Some(from_trait) = tcx.lang_items().from_trait() else {
        return Ok(None);
    };
    let Some(into_trait) = tcx.get_diagnostic_item(rustc_span::sym::Into) else {
        return Ok(None);
    };
    if from_trait.is_local()
        || from_trait.krate != core_crate
        || into_trait.is_local()
        || into_trait.krate != core_crate
    {
        return Ok(None);
    }
    let via_into = match tcx.trait_of_assoc(def_id) {
        Some(trait_did) if trait_did == from_trait => false,
        Some(trait_did) if trait_did == into_trait => true,
        _ => return Ok(None),
    };
    // Both trait methods take `[Self, T]` and no other generic argument.
    let [self_arg, param_arg] = fn_args.as_slice() else {
        return Ok(None);
    };
    let (Some(self_ty), Some(param_ty)) = (self_arg.as_type(), param_arg.as_type()) else {
        return Ok(None);
    };
    let (Ok(self_int), Ok(param_int)) = (int_ty(self_ty), int_ty(param_ty)) else {
        return Ok(None);
    };
    // `<$large as From<$small>>::from` and `<$small as Into<$large>>::into`.
    let (src, dst, src_ty, dst_ty) = if via_into {
        (self_int, param_int, self_ty, param_ty)
    } else {
        (param_int, self_int, param_ty, self_ty)
    };
    if !src.lossless_from_admitted(dst) {
        return Ok(None);
    }
    let from_args = tcx.mk_args(&[dst_ty.into(), src_ty.into()]);
    let from_method = if via_into {
        verify_sysroot_blanket_forwarding(
            tcx,
            typing_env,
            "core::convert::Into::into",
            // `#[track_caller]` is admitted: see the doc comment above.
            true,
            (def_id, fn_args, into_trait),
            (from_trait, from_args),
        )?
    } else {
        def_id
    };
    verify_sysroot_int_from_impl(tcx, typing_env, from_method, from_args, from_trait, src, dst)?;
    Ok(Some(ir::CoreCallOp::IntFrom { src, dst }))
}

/// Verify that `<dst as From<src>>::from` (`from_method` with `from_args`)
/// resolves to a non-generic sysroot `core` impl of `from_trait` whose
/// `instance_mir` is exactly `_0 = copy _1 as dst (IntToInt); return`, the
/// body that `Trusted.MirSemantics.execIntFrom` models for
/// `CoreCallOp.intFrom`.
///
/// `library/core/src/convert/num.rs:72-86`, `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`:
///
/// ```text
/// macro_rules! impl_from {
///     ($small:ty => $large:ty, $(#[$attrs:meta]),+) => {
///         $(#[$attrs])+
///         #[rustc_const_unstable(feature = "const_convert", issue = "143773")]
///         impl const From<$small> for $large {
///             #[doc = concat!("Converts from [`", stringify!($small), "`] to [`", stringify!($large), "`] losslessly.")]
///             #[inline(always)]
///             fn from(small: $small) -> Self {
///                 debug_assert!(<$large>::MIN as i128 <= <$small>::MIN as i128);
///                 debug_assert!(<$small>::MAX as u128 <= <$large>::MAX as u128);
///                 small as Self
///             }
///         }
///     }
/// }
/// ```
///
/// The two `debug_assert!`s compare constants and hold for every pair that
/// [`IntTy::lossless_from_admitted`] lists. The sysroot that ships with the
/// pinned toolchain is built without debug assertions, so its body is the
/// cast alone. A sysroot built with them has a different body, and the call
/// is refused here.
fn verify_sysroot_int_from_impl<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    from_method: DefId,
    from_args: ty::GenericArgsRef<'tcx>,
    from_trait: DefId,
    src: IntTy,
    dst: IntTy,
) -> Result<()> {
    let context = "core::convert::From::from";
    if tcx.trait_of_assoc(from_method) != Some(from_trait) {
        return Err(format!(
            "{context}: `{}` is not a method of core::convert::From",
            tcx.def_path_str(from_method)
        ));
    }
    let inst = ty::Instance::try_resolve(tcx, typing_env, from_method, from_args)
        .map_err(|err| format!("{context}: failed to resolve From impl: {err:?}"))?
        .ok_or_else(|| format!("{context}: unresolvable From impl"))?;
    let ty::InstanceKind::Item(impl_method_did) = inst.def else {
        return Err(format!("{context}: unexpected non-item From instance {:?}", inst.def));
    };
    if impl_method_did.is_local() || Some(impl_method_did.krate) != sysroot_core_crate(tcx) {
        return Err(format!(
            "{context}: non-core From impl `{}` is unsupported",
            tcx.def_path_str(impl_method_did)
        ));
    }
    let impl_did = tcx
        .impl_of_assoc(impl_method_did)
        .ok_or_else(|| format!("{context}: resolved From method lacks parent impl"))?;
    if tcx.associated_item(impl_method_did).trait_item_def_id() != Some(from_method)
        || tcx.impl_trait_header(impl_did).trait_ref.skip_binder().def_id != from_trait
    {
        return Err(format!("{context}: resolved method does not implement core::convert::From"));
    }
    if tcx.intrinsic(impl_method_did).is_some()
        || tcx.generics_of(impl_method_did).count() != 0
        || !tcx.predicates_of(impl_method_did).predicates.is_empty()
        || !inst.args.is_empty()
    {
        return Err(format!(
            "{context}: generic or intrinsic From impl `{}` is unsupported",
            tcx.def_path_str(impl_method_did)
        ));
    }
    codegen_attrs_for_def(tcx, impl_method_did, false)?;
    let sig = tcx.fn_sig(impl_method_did).instantiate_identity().skip_binder();
    if sig.abi() != ExternAbi::Rust
        || sig.c_variadic()
        || sig.inputs().len() != 1
        || int_ty(sig.inputs()[0]) != Ok(src)
        || int_ty(sig.output()) != Ok(dst)
    {
        return Err(format!(
            "{context}: signature of `{}` disagrees with ({src:?}) -> {dst:?}",
            tcx.def_path_str(impl_method_did)
        ));
    }
    let body = tcx.instance_mir(ty::InstanceKind::Item(impl_method_did));
    if body.arg_count != 1
        || body.tainted_by_errors.is_some()
        || body.coroutine.is_some()
        || body.spread_arg.is_some()
        || body.basic_blocks.len() != 1
        || body.local_decls.len() < 2
    {
        return Err(format!(
            "{context}: sysroot MIR of `{}` is not a single-block integer cast",
            tcx.def_path_str(impl_method_did)
        ));
    }
    if int_ty(body.local_decls[mir::RETURN_PLACE].ty) != Ok(dst)
        || int_ty(body.local_decls[mir::Local::from_usize(1)].ty) != Ok(src)
    {
        return Err(format!(
            "{context}: sysroot MIR local types disagree with ({src:?}) -> {dst:?}"
        ));
    }
    let entry_bb = &body.basic_blocks[mir::START_BLOCK];
    if entry_bb.is_cleanup {
        return Err(format!("{context}: entry block is unexpectedly cleanup"));
    }
    let mut saw_cast = false;
    for stmt in &entry_bb.statements {
        match &stmt.kind {
            mir::StatementKind::Nop => {}
            mir::StatementKind::StorageLive(l) | mir::StatementKind::StorageDead(l)
                if l.as_usize() > 1 => {}
            mir::StatementKind::Assign(assign) => {
                let (place, rvalue) = &**assign;
                if !place.projection.is_empty() || place.local != mir::RETURN_PLACE {
                    return Err(format!("{context}: unexpected assignment target {place:?}"));
                }
                if saw_cast {
                    return Err(format!("{context}: multiple assignments to _0 in sysroot MIR"));
                }
                let mir::Rvalue::Cast(mir::CastKind::IntToInt, operand, cast_ty) = rvalue else {
                    return Err(format!(
                        "{context}: expected IntToInt cast assignment to _0, got {rvalue:?}"
                    ));
                };
                if !is_arg1_operand(operand) || int_ty(*cast_ty) != Ok(dst) {
                    return Err(format!("{context}: unexpected cast `{rvalue:?}` in sysroot MIR"));
                }
                saw_cast = true;
            }
            other => {
                return Err(format!("{context}: unexpected statement {other:?} in sysroot MIR"));
            }
        }
    }
    if !saw_cast {
        return Err(format!("{context}: missing cast assignment to _0 in sysroot MIR"));
    }
    if !matches!(entry_bb.terminator.as_ref().map(|t| &t.kind), Some(mir::TerminatorKind::Return)) {
        return Err(format!(
            "{context}: expected Return terminator in sysroot MIR, got {:?}",
            entry_bb.terminator.as_ref().map(|t| &t.kind)
        ));
    }
    Ok(())
}

/// Whether `operand` reads the whole first argument, `_1`.
pub(super) fn is_arg1_operand(operand: &mir::Operand<'_>) -> bool {
    match operand {
        mir::Operand::Copy(place) | mir::Operand::Move(place) => {
            place.projection.is_empty() && place.local.as_u32() == 1
        }
        mir::Operand::Constant(_) | mir::Operand::RuntimeChecks(_) => false,
    }
}

/// Verify that a call of a one-argument conversion trait method (`method`
/// with `method_args`, of `blanket_trait`) resolves to a sysroot `core` impl
/// whose `instance_mir` is exactly one call of a `target_trait` method with
/// `_1` into `_0`, followed by `return`. Return that method after checking
/// that the impl calls it with `expected_target_args`. `context` names the
/// call in errors, and `admit_track_caller` says whether the impl may be
/// `#[track_caller]`.
///
/// This is the shape of the blanket impls `impl<T, U> Into<U> for T` (which
/// forwards to `U::from`) and `impl<T, U> TryInto<U> for T` (which forwards
/// to `U::try_from`, [`super::try_verify_sysroot_int_try_from_call`]).
///
/// `library/core/src/convert/mod.rs:764-780`, `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`:
///
/// > // From implies Into
/// > #[stable(feature = "rust1", since = "1.0.0")]
/// > #[rustc_const_unstable(feature = "const_convert", issue = "143773")]
/// > impl<T, U> const Into<U> for T
/// > where
/// >     U: [const] From<T>,
/// > {
/// >     /// Calls `U::from(self)`.
/// >     ///
/// >     /// That is, this conversion is whatever the implementation of
/// >     /// <code>[From]&lt;T&gt; for U</code> chooses to do.
/// >     #[inline]
/// >     #[track_caller]
/// >     fn into(self) -> U {
/// >         U::from(self)
/// >     }
/// > }
pub(super) fn verify_sysroot_blanket_forwarding<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    context: &str,
    admit_track_caller: bool,
    (method, method_args, blanket_trait): (DefId, ty::GenericArgsRef<'tcx>, DefId),
    (target_trait, expected_target_args): (DefId, ty::GenericArgsRef<'tcx>),
) -> Result<DefId> {
    let inst = ty::Instance::try_resolve(tcx, typing_env, method, method_args)
        .map_err(|err| format!("{context}: failed to resolve forwarding impl: {err:?}"))?
        .ok_or_else(|| format!("{context}: unresolvable forwarding impl"))?;
    let ty::InstanceKind::Item(impl_method_did) = inst.def else {
        return Err(format!("{context}: unexpected non-item forwarding instance {:?}", inst.def));
    };
    if impl_method_did.is_local() || Some(impl_method_did.krate) != sysroot_core_crate(tcx) {
        return Err(format!(
            "{context}: non-core forwarding impl `{}` is unsupported",
            tcx.def_path_str(impl_method_did)
        ));
    }
    let impl_did = tcx
        .impl_of_assoc(impl_method_did)
        .ok_or_else(|| format!("{context}: resolved forwarding method lacks parent impl"))?;
    if tcx.associated_item(impl_method_did).trait_item_def_id() != Some(method)
        || tcx.impl_trait_header(impl_did).trait_ref.skip_binder().def_id != blanket_trait
        || tcx.intrinsic(impl_method_did).is_some()
    {
        return Err(format!("{context}: resolved method does not implement the called trait"));
    }
    codegen_attrs_for_def(tcx, impl_method_did, admit_track_caller)?;
    let body = tcx.instance_mir(ty::InstanceKind::Item(impl_method_did));
    if body.arg_count != 1
        || body.tainted_by_errors.is_some()
        || body.coroutine.is_some()
        || body.spread_arg.is_some()
        || body.basic_blocks.len() != 2
        || body.local_decls.len() < 2
    {
        return Err(format!("{context}: unexpected forwarding MIR shape"));
    }
    let entry_bb = &body.basic_blocks[mir::START_BLOCK];
    if entry_bb.is_cleanup {
        return Err(format!("{context}: forwarding entry block is cleanup"));
    }
    if let Some(stmt) = entry_bb.statements.iter().find(|s| !is_forwarding_noop_stmt(&s.kind)) {
        return Err(format!("{context}: unexpected forwarding statement {:?}", stmt.kind));
    }
    let Some(term) = entry_bb.terminator.as_ref() else {
        return Err(format!("{context}: missing forwarding terminator"));
    };
    let mir::TerminatorKind::Call {
        func,
        args,
        destination,
        target: Some(ret_bb_idx),
        unwind,
        call_source,
        ..
    } = &term.kind
    else {
        return Err(format!("{context}: expected forwarding Call terminator, got {:?}", term.kind));
    };
    check_call_source(*call_source)?;
    if matches!(unwind, mir::UnwindAction::Cleanup(_)) {
        return Err(format!("{context}: unexpected cleanup unwind in forwarding impl"));
    }
    if !destination.projection.is_empty() || destination.local != mir::RETURN_PLACE {
        return Err(format!("{context}: forwarding Call destination is not _0"));
    }
    if args.len() != 1 || !is_arg1_operand(&args[0].node) {
        return Err(format!("{context}: forwarding Call argument is not _1"));
    }
    let mir::Operand::Constant(const_op) = func else {
        return Err(format!("{context}: indirect call in forwarding impl"));
    };
    let ty::FnDef(inner_fn_did, inner_poly_args) = *const_op.const_.ty().kind() else {
        return Err(format!("{context}: non-FnDef call in forwarding impl"));
    };
    if tcx.trait_of_assoc(inner_fn_did) != Some(target_trait) {
        return Err(format!(
            "{context}: forwarding impl calls unexpected def `{}`",
            tcx.def_path_str(inner_fn_did)
        ));
    }
    let ret_bb = &body.basic_blocks[*ret_bb_idx];
    if *ret_bb_idx == mir::START_BLOCK || ret_bb.is_cleanup {
        return Err(format!("{context}: unexpected forwarding return block"));
    }
    if let Some(stmt) = ret_bb.statements.iter().find(|s| !is_forwarding_noop_stmt(&s.kind)) {
        return Err(format!(
            "{context}: unexpected statement {:?} in forwarding return block",
            stmt.kind
        ));
    }
    if !matches!(ret_bb.terminator.as_ref().map(|t| &t.kind), Some(mir::TerminatorKind::Return)) {
        return Err(format!("{context}: forwarding return block does not Return"));
    }
    // Instantiate the forwarded call's generic arguments, `[U, T]`.
    let inner_args = tcx
        .try_normalize_erasing_regions(
            typing_env,
            ty::EarlyBinder::bind(inner_poly_args).instantiate(tcx, inst.args),
        )
        .map_err(|_| format!("{context}: failed to normalize forwarded args"))?;
    if inner_args != expected_target_args {
        return Err(format!(
            "{context}: forwarded args {inner_args:?} disagree with {expected_target_args:?}"
        ));
    }
    Ok(inner_fn_did)
}

/// Whether `stmt` is a `Nop` or a storage marker of a temporary (a local
/// after the single argument `_1`).
fn is_forwarding_noop_stmt(stmt: &mir::StatementKind<'_>) -> bool {
    match stmt {
        mir::StatementKind::Nop => true,
        mir::StatementKind::StorageLive(local) | mir::StatementKind::StorageDead(local) => {
            local.as_usize() > 1
        }
        _ => false,
    }
}
