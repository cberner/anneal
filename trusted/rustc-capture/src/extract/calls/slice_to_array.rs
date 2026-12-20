// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Recognition of the sysroot `core` slice-to-array conversions, the
//! `TryFrom<&[T]>` impls for `[T; N]` and `&[T; N]`, and of the `TryInto`
//! blanket impl that forwards to them.

use rustc_middle::ty::{self, TyCtxt, TypingEnv};
use rustc_span::def_id::DefId;

use crate::extract::{Result, codegen_attrs_for_def};
use crate::ir;

use super::{
    core_def_path, sysroot_core_crate, verify_pointee_v2_layout, verify_sysroot_blanket_forwarding,
};

/// The resolved `try_from` of
/// `impl<T, const N: usize> TryFrom<&[T]> for [T; N] where T: Copy`, as
/// [`core_def_path`] names it.
const ARRAY_TRY_FROM_SLICE: &str =
    "core::array::<impl core::convert::TryFrom<&[T]> for [T; N]>::try_from";

/// The resolved `try_from` of
/// `impl<'a, T, const N: usize> TryFrom<&'a [T]> for &'a [T; N]`, as
/// [`core_def_path`] names it.
const ARRAY_REF_TRY_FROM_SLICE: &str =
    "core::array::<impl core::convert::TryFrom<&'a [T]> for &'a [T; N]>::try_from";

/// Recognize a slice-to-array conversion call and return
/// [`ir::CoreCallOp::ArrayTryFromSlice`] or
/// [`ir::CoreCallOp::ArrayRefTryFromSlice`] for it:
/// `<[T; N] as core::convert::TryFrom<&[T]>>::try_from`,
/// `<&[T; N] as core::convert::TryFrom<&[T]>>::try_from`, or
/// `<&[T] as core::convert::TryInto<U>>::try_into` for `U` one of those two
/// array types.
///
/// The call must name the trait method of the `TryFrom` or `TryInto`
/// diagnostic item, both in the authenticated sysroot `core`, with a shared
/// slice reference as the source type and an array, or a shared reference to
/// an array, of the same element type as the target type. Any other call
/// returns `Ok(None)` and is classified by the rest of
/// [`super::core_call_op`]; in particular the `&mut [T]` conversions stay
/// refused there.
///
/// A `TryFrom` call must resolve to one of the two `core` impls below. A
/// `TryInto` call must resolve to the blanket impl, whose body must forward to
/// that same `TryFrom` impl ([`verify_sysroot_blanket_forwarding`]).
///
/// `library/core/src/array/mod.rs:252-262,304-311`, `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`:
///
/// > impl<T, const N: usize> const TryFrom<&[T]> for [T; N]
/// > where
/// >     T: Copy,
/// > {
/// >     type Error = TryFromSliceError;
/// >
/// >     #[inline]
/// >     fn try_from(slice: &[T]) -> Result<[T; N], TryFromSliceError> {
/// >         <&Self>::try_from(slice).copied()
/// >     }
/// > }
/// > ...
/// > impl<'a, T, const N: usize> const TryFrom<&'a [T]> for &'a [T; N] {
/// >     type Error = TryFromSliceError;
/// >
/// >     #[inline]
/// >     fn try_from(slice: &'a [T]) -> Result<&'a [T; N], TryFromSliceError> {
/// >         slice.as_array().ok_or(TryFromSliceError(()))
/// >     }
/// > }
///
/// Both impls are generic over `T` and `N` in sysroot `core`, so no
/// crate-local impl can overlap them, and the op keeps the `--exclude-trait`
/// disjointness invariant of [`super::core_call_op`]: every impl that runs is
/// resolved here and required to be in sysroot `core`.
pub(in crate::extract) fn try_verify_sysroot_slice_to_array_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def_id: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<ir::CoreCallOp>> {
    let Some(core_crate) = sysroot_core_crate(tcx) else {
        return Ok(None);
    };
    let Some(try_from_trait) = tcx.get_diagnostic_item(rustc_span::sym::TryFrom) else {
        return Ok(None);
    };
    let Some(try_into_trait) = tcx.get_diagnostic_item(rustc_span::sym::TryInto) else {
        return Ok(None);
    };
    if try_from_trait.is_local()
        || try_from_trait.krate != core_crate
        || try_into_trait.is_local()
        || try_into_trait.krate != core_crate
    {
        return Ok(None);
    }
    let via_try_into = match tcx.trait_of_assoc(def_id) {
        Some(trait_did) if trait_did == try_from_trait => false,
        Some(trait_did) if trait_did == try_into_trait => true,
        _ => return Ok(None),
    };
    // Both trait methods take `[Self, T]` and no other generic argument.
    let [self_arg, param_arg] = fn_args.as_slice() else {
        return Ok(None);
    };
    let (Some(self_ty), Some(param_ty)) = (self_arg.as_type(), param_arg.as_type()) else {
        return Ok(None);
    };
    // `<$target as TryFrom<$source>>::try_from` and
    // `<$source as TryInto<$target>>::try_into`.
    let (src_ty, dst_ty) = if via_try_into { (self_ty, param_ty) } else { (param_ty, self_ty) };
    let ty::Ref(_, src_pointee, ty::Mutability::Not) = *src_ty.kind() else {
        return Ok(None);
    };
    let ty::Slice(src_elem) = *src_pointee.kind() else {
        return Ok(None);
    };
    let (by_ref, array_ty) = match *dst_ty.kind() {
        ty::Array(..) => (false, dst_ty),
        ty::Ref(_, pointee, ty::Mutability::Not) if matches!(pointee.kind(), ty::Array(..)) => {
            (true, pointee)
        }
        _ => return Ok(None),
    };
    let ty::Array(dst_elem, _) = *array_ty.kind() else {
        return Ok(None);
    };
    if dst_elem != src_elem {
        return Ok(None);
    }
    let try_from_args = tcx.mk_args(&[dst_ty.into(), src_ty.into()]);
    let try_from_method = if via_try_into {
        verify_sysroot_blanket_forwarding(
            tcx,
            typing_env,
            "core::convert::TryInto::try_into",
            false,
            (def_id, fn_args, try_into_trait),
            (try_from_trait, try_from_args),
        )?
    } else {
        def_id
    };
    let expected = if by_ref { ARRAY_REF_TRY_FROM_SLICE } else { ARRAY_TRY_FROM_SLICE };
    verify_sysroot_slice_to_array_impl(
        tcx,
        typing_env,
        try_from_method,
        try_from_args,
        try_from_trait,
        expected,
    )?;
    // The model reads and points at `[T; N]` with its Profile v2 layout, so
    // that layout must agree with `rustc`'s.
    let ir::Ty::Array { elem, len } =
        verify_pointee_v2_layout(tcx, typing_env, array_ty, "core::convert::TryFrom::try_from")?
    else {
        return Err(format!("core::convert::TryFrom::try_from: `{array_ty:?}` is not an array"));
    };
    Ok(Some(if by_ref {
        ir::CoreCallOp::ArrayRefTryFromSlice { elem: *elem, len }
    } else {
        ir::CoreCallOp::ArrayTryFromSlice { elem: *elem, len }
    }))
}

/// Check that `<dst as TryFrom<src>>::try_from`, with
/// `try_from_args = [dst, src]`, resolves to the `core` impl whose method
/// [`core_def_path`] names `expected`.
fn verify_sysroot_slice_to_array_impl<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    try_from_method: DefId,
    try_from_args: ty::GenericArgsRef<'tcx>,
    try_from_trait: DefId,
    expected: &str,
) -> Result<()> {
    let context = "core::convert::TryFrom::try_from";
    if tcx.trait_of_assoc(try_from_method) != Some(try_from_trait) {
        return Err(format!(
            "{context}: `{}` is not a method of core::convert::TryFrom",
            tcx.def_path_str(try_from_method)
        ));
    }
    let inst = ty::Instance::try_resolve(tcx, typing_env, try_from_method, try_from_args)
        .map_err(|err| format!("{context}: failed to resolve TryFrom impl: {err:?}"))?
        .ok_or_else(|| format!("{context}: unresolvable TryFrom impl"))?;
    let ty::InstanceKind::Item(impl_method_did) = inst.def else {
        return Err(format!("{context}: unexpected non-item TryFrom instance {:?}", inst.def));
    };
    if impl_method_did.is_local() || Some(impl_method_did.krate) != sysroot_core_crate(tcx) {
        return Err(format!(
            "{context}: non-core TryFrom impl `{}` is unsupported",
            tcx.def_path_str(impl_method_did)
        ));
    }
    let impl_did = tcx
        .impl_of_assoc(impl_method_did)
        .ok_or_else(|| format!("{context}: resolved TryFrom method lacks parent impl"))?;
    if tcx.associated_item(impl_method_did).trait_item_def_id() != Some(try_from_method)
        || tcx.impl_trait_header(impl_did).trait_ref.skip_binder().def_id != try_from_trait
        || tcx.intrinsic(impl_method_did).is_some()
    {
        return Err(format!(
            "{context}: resolved method does not implement core::convert::TryFrom"
        ));
    }
    let path = core_def_path(tcx, impl_method_did);
    if path.as_deref() != Some(expected) {
        return Err(format!(
            "{context}: resolved impl `{}` is not `{expected}`",
            path.unwrap_or_else(|| tcx.def_path_str(impl_method_did))
        ));
    }
    codegen_attrs_for_def(tcx, impl_method_did, false)?;
    Ok(())
}
