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

use crate::extract::Result;
use crate::ir;

use super::conversions::{ConversionCall, ConversionKind};
use super::{core_def_path, verify_pointee_v2_layout};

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
/// that same `TryFrom` impl ([`ConversionCall::resolve_impl`]).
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
    let Some(call) = ConversionCall::recognize(tcx, ConversionKind::Checked, def_id, fn_args)
    else {
        return Ok(None);
    };
    let (src_ty, dst_ty) = (call.src, call.dst);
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
    let context = call.context();
    let expected = if by_ref { ARRAY_REF_TRY_FROM_SLICE } else { ARRAY_TRY_FROM_SLICE };
    let impl_method = call.resolve_impl(tcx, typing_env)?.def_id();
    let path = core_def_path(tcx, impl_method);
    if path.as_deref() != Some(expected) {
        return Err(format!(
            "{context}: resolved impl `{}` is not `{expected}`",
            path.unwrap_or_else(|| tcx.def_path_str(impl_method))
        ));
    }
    // The model reads and points at `[T; N]` with its Profile v2 layout, so
    // that layout must agree with `rustc`'s.
    let ir::Ty::Array { elem, len } = verify_pointee_v2_layout(tcx, typing_env, array_ty, context)?
    else {
        return Err(format!("{context}: `{array_ty:?}` is not an array"));
    };
    Ok(Some(if by_ref {
        ir::CoreCallOp::ArrayRefTryFromSlice { elem: *elem, len }
    } else {
        ir::CoreCallOp::ArrayTryFromSlice { elem: *elem, len }
    }))
}
