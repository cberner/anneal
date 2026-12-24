// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integer conversions, bit operations, `size_of`, and `unwrap` core calls of
//! Profile v2, matching `execCoreCallOp` in
//! `Trusted.MirSemantics.Step.CoreDispatchV2` and `execCoreContractOpOutcome`
//! in `Trusted.MirSemantics.CoreContracts`.

use alloc::{boxed::Box, vec};

use super::CoreCallValue;
use crate::{
    ir::{CastKind, CoreCallOp, IntTy, IntWidth, Mutability, Ty},
    memory::{
        MemoryState, TargetEndian, decode_uint, encode_uint, int_layout, layout_of_ty,
        ref_access_spans, refs_valid_in_mem, spans_pairwise_disjoint,
    },
    ops::eval_int_to_int_cast,
    target::TargetLayout,
    value::{
        FaultDetail, ScalarVal, Val, check_val, enum_admitted, is_data_ty_v2, is_sized_no_ref_v2,
        is_supported_v2_local_ty,
    },
};

pub(super) type OpResult = Result<CoreCallValue, FaultDetail>;

pub(super) fn signature_mismatch() -> FaultDetail {
    FaultDetail::unsupported("core call signature is outside the Profile v2 model")
}

pub(super) fn returned(val: Val) -> OpResult {
    Ok(CoreCallValue::Returned(val))
}

/// The scalar behind a well-formed integer argument of type `ity`.
pub(super) fn int_arg(arg: &(Ty, Val), ity: IntTy) -> Result<ScalarVal, FaultDetail> {
    match arg {
        (Ty::Int(arg_ty), Val::Scalar(sv))
            if *arg_ty == ity && sv.width == ity.width && sv.signed == ity.signed && sv.wf() =>
        {
            Ok(*sv)
        }
        _ => Err(signature_mismatch()),
    }
}

/// Evaluate one of the integer, `size_of`, and `unwrap` operations.
pub(super) fn exec_value_op_v2(
    mem: &MemoryState,
    op: &CoreCallOp,
    args: &[(Ty, Val)],
    dst_ty: &Ty,
    endian: TargetEndian,
) -> OpResult {
    match op {
        CoreCallOp::IntToLeBytes { int_ty } => {
            exec_int_to_bytes(TargetEndian::Little, *int_ty, args, dst_ty)
        }
        CoreCallOp::IntToBeBytes { int_ty } => {
            exec_int_to_bytes(TargetEndian::Big, *int_ty, args, dst_ty)
        }
        CoreCallOp::IntToNeBytes { int_ty } => exec_int_to_bytes(endian, *int_ty, args, dst_ty),
        CoreCallOp::IntFromLeBytes { int_ty } => {
            exec_int_from_bytes(TargetEndian::Little, *int_ty, args, dst_ty)
        }
        CoreCallOp::IntFromBeBytes { int_ty } => {
            exec_int_from_bytes(TargetEndian::Big, *int_ty, args, dst_ty)
        }
        CoreCallOp::IntFromNeBytes { int_ty } => exec_int_from_bytes(endian, *int_ty, args, dst_ty),
        CoreCallOp::IntFrom { src, dst } => {
            let [arg] = args else { return Err(signature_mismatch()) };
            if !int_from_admitted(*src, *dst) || !dst_ty.structural_eq(&Ty::Int(*dst)) {
                return Err(signature_mismatch());
            }
            let sv = int_arg(arg, *src)?;
            returned(eval_int_to_int_cast(CastKind::IntToInt, &Val::Scalar(sv), dst_ty)?)
        }
        CoreCallOp::IntTryFrom { src, dst } => exec_int_try_from(*src, *dst, args, dst_ty),
        CoreCallOp::NumRotateLeft(ity) => exec_rotate(*ity, true, args, dst_ty),
        CoreCallOp::NumRotateRight(ity) => exec_rotate(*ity, false, args, dst_ty),
        CoreCallOp::NumSwapBytes(ity) => {
            let [arg] = args else { return Err(signature_mismatch()) };
            if !dst_ty.structural_eq(&Ty::Int(*ity)) {
                return Err(signature_mismatch());
            }
            let bytes =
                encode_uint(TargetEndian::Little, byte_size(*ity), int_arg(arg, *ity)?.bits);
            returned(scalar(*ity, decode_uint(TargetEndian::Big, &bytes)))
        }
        CoreCallOp::MemSizeOf { ty } => {
            let admitted = args.is_empty()
                && dst_ty.is_usize()
                && !ty.is_unsized()
                && is_supported_v2_local_ty(ty);
            match layout_of_ty(ty, true) {
                Some(lay) if admitted && lay.size < TargetLayout::current().isize_max_bytes() => {
                    returned(Val::usize_val(lay.size))
                }
                _ => Err(FaultDetail::unsupported("size_of a type without a Profile v2 layout")),
            }
        }
        CoreCallOp::OptionUnwrap { inner } => exec_option_unwrap(mem, endian, inner, args, dst_ty),
        CoreCallOp::ResultUnwrap { ok_ty, err_ty } => {
            exec_result_unwrap(mem, endian, ok_ty, err_ty, args, dst_ty)
        }
        CoreCallOp::PtrCast { mutability } => exec_ptr_cast(*mutability, args, dst_ty),
        _ => Err(signature_mismatch()),
    }
}

fn byte_size(ity: IntTy) -> usize {
    int_layout(ity.width).size as usize
}

pub(super) fn scalar(ity: IntTy, bits: u128) -> Val {
    Val::Scalar(ScalarVal::new(ity.width, ity.signed, bits))
}

fn is_byte_array(ty: &Ty, len: usize) -> bool {
    matches!(ty, Ty::Array { elem, len: n }
        if *n == len as u64 && **elem == Ty::Int(IntTy { width: IntWidth::I8, signed: false }))
}

fn exec_int_to_bytes(order: TargetEndian, ity: IntTy, args: &[(Ty, Val)], dst_ty: &Ty) -> OpResult {
    let [arg] = args else { return Err(signature_mismatch()) };
    if !is_byte_array(dst_ty, byte_size(ity)) {
        return Err(signature_mismatch());
    }
    let bytes = encode_uint(order, byte_size(ity), int_arg(arg, ity)?.bits);
    returned(Val::Array(bytes.into_iter().map(Val::u8).collect()))
}

fn exec_int_from_bytes(
    order: TargetEndian,
    ity: IntTy,
    args: &[(Ty, Val)],
    dst_ty: &Ty,
) -> OpResult {
    let [(arg_ty, arg @ Val::Array(vs))] = args else { return Err(signature_mismatch()) };
    if !is_byte_array(arg_ty, byte_size(ity))
        || !check_val(arg, arg_ty, true)
        || !dst_ty.structural_eq(&Ty::Int(ity))
    {
        return Err(signature_mismatch());
    }
    let bytes: alloc::vec::Vec<u8> = vs
        .iter()
        .filter_map(|v| match v {
            Val::Scalar(sv) => Some(sv.truncated_bits() as u8),
            _ => None,
        })
        .collect();
    returned(scalar(ity, decode_uint(order, &bytes)))
}

/// Whether `impl From<src> for dst` exists in `core`
/// (`Trusted.MirSemantics.intFromPairAdmitted`).
fn int_from_admitted(src: IntTy, dst: IntTy) -> bool {
    use IntWidth::{I8, I16, Isize};
    if dst.width == Isize {
        return match src.width {
            I8 => dst.signed || !src.signed,
            I16 => src.signed == dst.signed,
            _ => false,
        };
    }
    src.width != Isize
        && byte_size(src) < byte_size(dst)
        && (src.signed == dst.signed || !src.signed)
}

/// `TryFrom` between integer types. The error holds an `IntErrorKind`-like
/// enum, of which `PosOverflow` is variant 2 and `NegOverflow` is variant 3.
fn exec_int_try_from(src: IntTy, dst: IntTy, args: &[(Ty, Val)], dst_ty: &Ty) -> OpResult {
    let [arg] = args else { return Err(signature_mismatch()) };
    let Ty::AdtEnum(aty) = dst_ty else { return Err(signature_mismatch()) };
    let [Ty::Struct(ok), Ty::Struct(err)] = aty.variants.as_slice() else {
        return Err(signature_mismatch());
    };
    let ([Ty::Int(ok_ty)], [Ty::Struct(err)]) = (ok.fields.as_slice(), err.fields.as_slice())
    else {
        return Err(signature_mismatch());
    };
    let [Ty::Enum(kind)] = err.fields.as_slice() else { return Err(signature_mismatch()) };
    if src == dst
        || int_from_admitted(src, dst)
        || *ok_ty != dst
        || !enum_admitted(kind)
        || kind.discriminants != [0, 1, 2, 3, 4, 5]
    {
        return Err(signature_mismatch());
    }
    let sv = int_arg(arg, src)?;
    let dst_bits = 8 * byte_size(dst) as u32;
    let overflow = if src.signed && sv.to_signed_i128() < 0 {
        let in_range = dst.signed && sv.to_signed_i128() >= i128::MIN >> (128 - dst_bits);
        (!in_range).then_some(3)
    } else {
        let max = if dst.signed { dst.width.mask() >> 1 } else { dst.width.mask() };
        (sv.bits > max).then_some(2)
    };
    let (variant, payload) = match overflow {
        Some(kind_variant) => {
            let kind = Val::EnumVal { ty: kind.clone(), variant: kind_variant };
            (1, Val::Tuple(vec![kind]))
        }
        None => (0, eval_int_to_int_cast(CastKind::IntToInt, &Val::Scalar(sv), &Ty::Int(dst))?),
    };
    returned(Val::AdtVal { variant, payload: Box::new(Val::Tuple(vec![payload])) })
}

fn exec_rotate(ity: IntTy, left: bool, args: &[(Ty, Val)], dst_ty: &Ty) -> OpResult {
    let [arg, amount] = args else { return Err(signature_mismatch()) };
    if !dst_ty.structural_eq(&Ty::Int(ity)) {
        return Err(signature_mismatch());
    }
    let bits = int_arg(arg, ity)?.bits;
    let width = 8 * byte_size(ity) as u32;
    let amount =
        int_arg(amount, IntTy { width: IntWidth::I32, signed: false })?.bits as u32 % width;
    let left_amount = if left { amount } else { (width - amount) % width };
    let rotated = if left_amount == 0 {
        bits
    } else {
        (bits << left_amount) | (bits >> (width - left_amount))
    };
    returned(scalar(ity, rotated))
}

/// `Option::unwrap`, also on an `Option` that was captured as a payload enum
/// because it has no layout of its own in the model.
fn exec_option_unwrap(
    mem: &MemoryState,
    endian: TargetEndian,
    inner: &Ty,
    args: &[(Ty, Val)],
    dst_ty: &Ty,
) -> OpResult {
    if !inner.structural_eq(dst_ty) {
        return Err(signature_mismatch());
    }
    const NONE: &str = "Option::unwrap on None";
    match args {
        [(Ty::Option { elem }, Val::OptionVal(opt))] if inner.structural_eq(elem) => match opt {
            Some(v) => {
                refs_valid_in_mem(mem, endian, inner, v)?;
                returned((**v).clone())
            }
            None => Ok(CoreCallValue::Panicked(NONE)),
        },
        [(Ty::AdtEnum(aty), Val::AdtVal { variant, payload })] => {
            let is_option = matches!(aty.variants.as_slice(), [Ty::Struct(none), Ty::Struct(some)]
                if none.fields.is_empty()
                    && matches!(some.fields.as_slice(), [t] if t.structural_eq(inner)));
            // Lean also requires that `Option<inner>` itself has no layout.
            if !is_option || crate::value::is_option_payload_supported_v2(inner) {
                return Err(signature_mismatch());
            }
            match (variant, payload.as_ref()) {
                (0, Val::Tuple(vs)) if vs.is_empty() => Ok(CoreCallValue::Panicked(NONE)),
                (1, Val::Tuple(vs)) if vs.len() == 1 => {
                    refs_valid_in_mem(mem, endian, inner, &vs[0])?;
                    if !spans_pairwise_disjoint(&ref_access_spans(inner, &vs[0]))
                        || !check_val(&vs[0], inner, true)
                    {
                        return Err(FaultDetail::undefined("invalid Option payload in unwrap"));
                    }
                    returned(vs[0].clone())
                }
                _ => Err(FaultDetail::undefined("invalid Option value in unwrap")),
            }
        }
        _ => Err(signature_mismatch()),
    }
}

fn exec_result_unwrap(
    mem: &MemoryState,
    endian: TargetEndian,
    ok_ty: &Ty,
    err_ty: &Ty,
    args: &[(Ty, Val)],
    dst_ty: &Ty,
) -> OpResult {
    let [(Ty::AdtEnum(aty), Val::AdtVal { variant, payload })] = args else {
        return Err(signature_mismatch());
    };
    let is_result = matches!(aty.variants.as_slice(), [Ty::Struct(ok), Ty::Struct(err)]
        if matches!(ok.fields.as_slice(), [t] if t.structural_eq(ok_ty))
            && matches!(err.fields.as_slice(), [t] if t.structural_eq(err_ty)));
    let shared_array = matches!(ok_ty, Ty::Ref { mutability: Mutability::Shared, pointee }
        if matches!(pointee.as_ref(), Ty::Array { elem, .. } if is_sized_no_ref_v2(elem)));
    if !is_result
        || !ok_ty.structural_eq(dst_ty)
        || !(is_data_ty_v2(ok_ty) || shared_array)
        || !is_data_ty_v2(err_ty)
    {
        return Err(signature_mismatch());
    }
    let invalid = || FaultDetail::undefined("invalid Result value in unwrap");
    let Val::Tuple(vs) = payload.as_ref() else { return Err(invalid()) };
    match (variant, vs.as_slice()) {
        (0, [v]) if check_val(v, ok_ty, true) => {
            refs_valid_in_mem(mem, endian, ok_ty, v)?;
            returned(v.clone())
        }
        (1, [e]) if check_val(e, err_ty, true) => {
            Ok(CoreCallValue::Panicked("Result::unwrap on Err"))
        }
        _ => Err(invalid()),
    }
}

/// `<*const T>::cast` and `<*mut T>::cast`, which keep the address and
/// provenance.
fn exec_ptr_cast(mutability: Mutability, args: &[(Ty, Val)], dst_ty: &Ty) -> OpResult {
    let (
        [(Ty::RawPtr { mutability: arg_mut, pointee }, val)],
        Ty::RawPtr { mutability: dst_mut, pointee: dst },
    ) = (args, dst_ty)
    else {
        return Err(signature_mismatch());
    };
    if *arg_mut != mutability || *dst_mut != mutability {
        return Err(signature_mismatch());
    }
    match (pointee.as_ref(), val, dst.as_ref()) {
        (Ty::Slice { elem }, Val::SlicePtr { .. }, Ty::Slice { elem: dst_elem })
            if !elem.is_unsized() && elem.structural_eq(dst_elem) =>
        {
            returned(val.clone())
        }
        (Ty::Str, Val::SlicePtr { .. }, Ty::Str) => returned(val.clone()),
        (Ty::Slice { elem }, Val::SlicePtr { ptr, .. }, dst)
            if !elem.is_unsized() && !dst.is_unsized() =>
        {
            returned(Val::Ptr(*ptr))
        }
        (Ty::Str, Val::SlicePtr { ptr, .. }, dst) if !dst.is_unsized() => returned(Val::Ptr(*ptr)),
        (src, Val::Ptr(ptr), dst) if !src.is_unsized() && !dst.is_unsized() => {
            returned(Val::Ptr(*ptr))
        }
        _ => Err(signature_mismatch()),
    }
}
