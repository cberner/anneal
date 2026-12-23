// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Packed-vector core calls of Profile v2: `simdSplat`, conversions to and from
//! arrays, the generic lane-wise operations on integers (`execSimdLanewiseV2`),
//! and the x86 and NEON intrinsics that have a model (`execX86V2`,
//! `execNeonV2`), all in `Trusted.MirSemantics.Step.CoreDispatchV2`.
//!
//! The evaluator computes every lane itself. It never executes a vector
//! instruction of the host.

use alloc::{boxed::Box, vec, vec::Vec};

use super::{CoreCallValue, values_v2::scalar};
use crate::{
    ir::{BinOp, CoreCallOp, IntTy, IntWidth, Mutability, SimdElemTy, Ty},
    memory::{TargetEndian, decode_uint},
    ops::eval_bin_op,
    value::{FaultDetail, ScalarVal, Val, check_val, simd_elem, simd_int_elem},
};

type OpResult = Result<CoreCallValue, FaultDetail>;

pub(super) fn signature_mismatch() -> FaultDetail {
    FaultDetail::unsupported("vector core call signature is outside the Profile v2 model")
}

/// Evaluate a portable SIMD operation or an x86 intrinsic.
pub(super) fn exec_simd_op_v2(op: &CoreCallOp, args: &[(Ty, Val)], dst_ty: &Ty) -> OpResult {
    let lanes = match op {
        CoreCallOp::SimdAdd { ty } => exec_lanewise(BinOp::Add, ty, args, dst_ty),
        CoreCallOp::SimdSub { ty } => exec_lanewise(BinOp::Sub, ty, args, dst_ty),
        CoreCallOp::SimdMul { ty } => exec_lanewise(BinOp::Mul, ty, args, dst_ty),
        CoreCallOp::SimdAnd { ty } => exec_lanewise(BinOp::BitAnd, ty, args, dst_ty),
        CoreCallOp::SimdOr { ty } => exec_lanewise(BinOp::BitOr, ty, args, dst_ty),
        CoreCallOp::SimdXor { ty } => exec_lanewise(BinOp::BitXor, ty, args, dst_ty),
        CoreCallOp::SimdDiv { ty } => exec_lanewise(BinOp::Div, ty, args, dst_ty),
        CoreCallOp::SimdRem { ty } => exec_lanewise(BinOp::Rem, ty, args, dst_ty),
        CoreCallOp::SimdShl { ty } => exec_lanewise(BinOp::ShlUnchecked, ty, args, dst_ty),
        CoreCallOp::SimdShr { ty } => exec_lanewise(BinOp::ShrUnchecked, ty, args, dst_ty),
        CoreCallOp::SimdEq { ty } => exec_lane_compare(BinOp::Eq, ty, args, dst_ty),
        CoreCallOp::SimdNe { ty } => exec_lane_compare(BinOp::Ne, ty, args, dst_ty),
        CoreCallOp::SimdLt { ty } => exec_lane_compare(BinOp::Lt, ty, args, dst_ty),
        CoreCallOp::SimdLe { ty } => exec_lane_compare(BinOp::Le, ty, args, dst_ty),
        CoreCallOp::SimdGt { ty } => exec_lane_compare(BinOp::Gt, ty, args, dst_ty),
        CoreCallOp::SimdGe { ty } => exec_lane_compare(BinOp::Ge, ty, args, dst_ty),
        CoreCallOp::SimdSplat { ty } => exec_splat(ty, args, dst_ty),
        CoreCallOp::SimdFromArray { ty } => exec_array_conversion(ty, args, dst_ty, true),
        CoreCallOp::SimdToArray { ty } => exec_array_conversion(ty, args, dst_ty, false),
        _ => exec_x86(op, args, dst_ty),
    }?;
    Ok(CoreCallValue::Returned(Val::Array(lanes)))
}

/// The lanes of an argument whose type is exactly `ty`.
pub(super) fn lanes_of<'a>(arg: &'a (Ty, Val), ty: &Ty) -> Result<&'a [Val], FaultDetail> {
    match arg {
        (arg_ty, val @ Val::Array(lanes))
            if arg_ty.structural_eq(ty) && check_val(val, ty, true) =>
        {
            Ok(lanes)
        }
        _ => Err(signature_mismatch()),
    }
}

/// A lane-wise wrapping or bitwise operation on two vectors of type `ty`.
fn exec_lanewise(
    op: BinOp,
    ty: &Ty,
    args: &[(Ty, Val)],
    dst_ty: &Ty,
) -> Result<Vec<Val>, FaultDetail> {
    let [lhs, rhs] = args else { return Err(signature_mismatch()) };
    if simd_int_elem(ty).is_none() || !dst_ty.structural_eq(ty) {
        return Err(signature_mismatch());
    }
    let (lhs, rhs) = (lanes_of(lhs, ty)?, lanes_of(rhs, ty)?);
    lhs.iter().zip(rhs).map(|(l, r)| eval_bin_op(op, l, r)).collect()
}

/// Compare two vectors of type `ty`. A lane of the result is all ones where the
/// comparison holds and zero elsewhere. Its sign is that of the lanes of
/// `dst_ty`.
fn exec_lane_compare(
    op: BinOp,
    ty: &Ty,
    args: &[(Ty, Val)],
    dst_ty: &Ty,
) -> Result<Vec<Val>, FaultDetail> {
    let [lhs, rhs] = args else { return Err(signature_mismatch()) };
    let (Some(elem), Some(mask), Ty::Simd { lanes, .. }, Ty::Simd { lanes: mask_lanes, .. }) =
        (simd_int_elem(ty), simd_int_elem(dst_ty), ty, dst_ty)
    else {
        return Err(signature_mismatch());
    };
    if mask.width != elem.width || mask_lanes != lanes {
        return Err(signature_mismatch());
    }
    let lane = |holds: bool| {
        Val::Scalar(ScalarVal::new(mask.width, mask.signed, if holds { u128::MAX } else { 0 }))
    };
    let (lhs, rhs) = (lanes_of(lhs, ty)?, lanes_of(rhs, ty)?);
    lhs.iter().zip(rhs).map(|(l, r)| Ok(lane(eval_bin_op(op, l, r)? == Val::Bool(true)))).collect()
}

/// `From` between a vector of type `ty` and the array of its lanes.
fn exec_array_conversion(
    ty: &Ty,
    args: &[(Ty, Val)],
    dst_ty: &Ty,
    to_vector: bool,
) -> Result<Vec<Val>, FaultDetail> {
    let (Some(elem), Ty::Simd { lanes, .. }, [arg]) = (simd_elem(ty), ty, args) else {
        return Err(signature_mismatch());
    };
    let array = Ty::Array { elem: Box::new(elem), len: *lanes as u64 };
    let (from, to) = if to_vector { (&array, ty) } else { (ty, &array) };
    if !dst_ty.structural_eq(to) {
        return Err(signature_mismatch());
    }
    lanes_of(arg, from).map(<[Val]>::to_vec)
}

/// Copy one scalar to every lane of `ty`.
fn exec_splat(ty: &Ty, args: &[(Ty, Val)], dst_ty: &Ty) -> Result<Vec<Val>, FaultDetail> {
    let (Some(elem), Ty::Simd { lanes, .. }, [(arg_ty, val)]) = (simd_elem(ty), ty, args) else {
        return Err(signature_mismatch());
    };
    if !dst_ty.structural_eq(ty) || !arg_ty.structural_eq(&elem) || !check_val(val, arg_ty, true) {
        return Err(signature_mismatch());
    }
    Ok(vec![val.clone(); *lanes])
}

const fn neon_ty(width: IntWidth, lanes: usize, align_log2: u32) -> Ty {
    Ty::Simd { elem: SimdElemTy::Int(IntTy { width, signed: false }), lanes, align_log2 }
}

const U8X16: Ty = neon_ty(IntWidth::I8, 16, 4);
const U64X2: Ty = neon_ty(IntWidth::I64, 2, 4);
const U32X2: Ty = neon_ty(IntWidth::I32, 2, 3);
const U32X4: Ty = neon_ty(IntWidth::I32, 4, 4);

/// The element type and length of the array that a modeled NEON load (`Shared`)
/// or store (`Mut`) of `vector` covers, matching
/// `Trusted.MirSemantics.neonTransferV2`. No store of bytes is modeled.
pub(super) fn neon_transfer(mutability: Mutability, vector: &Ty) -> Option<(Ty, u64)> {
    let int = |width| Ty::Int(IntTy { width, signed: false });
    if vector.structural_eq(&U64X2) {
        Some((int(IntWidth::I64), 2))
    } else if mutability == Mutability::Shared && vector.structural_eq(&U8X16) {
        Some((int(IntWidth::I8), 16))
    } else {
        None
    }
}

/// Cast the element pointer of a NEON load or store to a pointer to its vector
/// type `ty`, matching `Trusted.MirSemantics.neonPtrCastV2`.
pub(super) fn neon_ptr_cast(
    mutability: Mutability,
    ty: &Ty,
    ptr: &(Ty, Val),
) -> Result<(Ty, Val), FaultDetail> {
    let raw = |pointee| Ty::RawPtr { mutability, pointee: Box::new(pointee) };
    match neon_transfer(mutability, ty) {
        Some((elem, _)) if ptr.0.structural_eq(&raw(elem.clone())) => {
            Ok((raw(ty.clone()), ptr.1.clone()))
        }
        _ => Err(signature_mismatch()),
    }
}

/// A NEON intrinsic on registers. Each one has a single signature.
pub(super) fn exec_neon(
    op: &CoreCallOp,
    args: &[(Ty, Val)],
    dst_ty: &Ty,
    endian: TargetEndian,
) -> OpResult {
    let bits = |arg, ty: &Ty| -> Result<Vec<u64>, FaultDetail> {
        lanes_of(arg, ty)?
            .iter()
            .map(|val| match val {
                Val::Scalar(sv) => Ok(sv.truncated_bits() as u64),
                _ => Err(signature_mismatch()),
            })
            .collect()
    };
    let map = |arg, f: &dyn Fn(u64) -> u64| -> Result<Vec<u64>, FaultDetail> {
        Ok(bits(arg, &U64X2)?.into_iter().map(f).collect())
    };
    let reinterpret = |arg, lane_bytes| -> Result<Vec<u64>, FaultDetail> {
        let bytes: Vec<u8> = bits(arg, &U8X16)?.into_iter().map(|byte| byte as u8).collect();
        Ok(bytes.chunks_exact(lane_bytes).map(|lane| decode_uint(endian, lane) as u64).collect())
    };
    // stdarch reverses both the input and output of `vget_low/high` on
    // big-endian targets. This exchanges the halves but keeps each pair
    // in order. `vmlal_high` applies `vget_high` to both multiplicands.
    let (low_start, high_start) = match endian {
        TargetEndian::Little => (0, 2),
        TargetEndian::Big => (2, 0),
    };
    let product = |lhs, rhs| -> Result<Vec<u64>, FaultDetail> {
        let (ty, i) = if matches!(op, CoreCallOp::NeonMlalHighU32) {
            (U32X4, high_start)
        } else {
            (U32X2, 0)
        };
        let (l, r) = (bits(lhs, &ty)?, bits(rhs, &ty)?);
        // Both factors fit in 32 bits, so the products fit in 64.
        Ok(vec![l[i] * r[i], l[i + 1] * r[i + 1]])
    };
    let (result_ty, lanes) = match (op, args) {
        (CoreCallOp::NeonReinterpretU64U8, [arg]) => (U64X2, reinterpret(arg, 8)?),
        (CoreCallOp::NeonReinterpretU32U8, [arg]) => (U32X4, reinterpret(arg, 4)?),
        (CoreCallOp::NeonUzp1U32 | CoreCallOp::NeonUzp2U32, [lhs, rhs]) => {
            let (a, b) = (bits(lhs, &U32X4)?, bits(rhs, &U32X4)?);
            // Reversing both inputs and the result flips the parity and
            // puts the second operand's lanes first.
            let second = matches!(op, CoreCallOp::NeonUzp2U32);
            let lanes = match (endian, second) {
                (TargetEndian::Little, false) => vec![a[0], a[2], b[0], b[2]],
                (TargetEndian::Little, true) => vec![a[1], a[3], b[1], b[3]],
                (TargetEndian::Big, false) => vec![b[1], b[3], a[1], a[3]],
                (TargetEndian::Big, true) => vec![b[0], b[2], a[0], a[2]],
            };
            (U32X4, lanes)
        }
        (CoreCallOp::NeonGetLowU32, [arg]) => {
            let lanes = bits(arg, &U32X4)?;
            (U32X2, vec![lanes[low_start], lanes[low_start + 1]])
        }
        (CoreCallOp::NeonMovnU64, [arg]) => (U32X2, map(arg, &|bits| bits)?),
        (CoreCallOp::NeonShrnU64 { imm: imm @ 1..=32 }, [arg]) => {
            (U32X2, map(arg, &|bits| bits >> imm)?)
        }
        (CoreCallOp::NeonShrU64 { imm: imm @ 1..=64 }, [arg]) => {
            (U64X2, map(arg, &|bits| bits.checked_shr(*imm as u32).unwrap_or(0))?)
        }
        (CoreCallOp::NeonShlU64 { imm: imm @ 0..=63 }, [arg]) => {
            (U64X2, map(arg, &|bits| bits << imm)?)
        }
        (CoreCallOp::NeonExtU64 { imm: imm @ 0..=1 }, [low, high]) => {
            let (low, high) = (bits(low, &U64X2)?, bits(high, &U64X2)?);
            let lanes = match (*imm, endian) {
                (0, _) => low,
                (_, TargetEndian::Little) => vec![low[1], high[0]],
                // The big-endian body reverses the lanes of both arguments and
                // of the result.
                (_, TargetEndian::Big) => vec![high[1], low[0]],
            };
            (U64X2, lanes)
        }
        (CoreCallOp::NeonMullU32, [lhs, rhs]) => (U64X2, product(lhs, rhs)?),
        (CoreCallOp::NeonMlalU32 | CoreCallOp::NeonMlalHighU32, [acc, lhs, rhs]) => {
            let products = product(lhs, rhs)?;
            let acc = bits(acc, &U64X2)?;
            (U64X2, acc.iter().zip(products).map(|(a, p)| a.wrapping_add(p)).collect())
        }
        _ => return Err(signature_mismatch()),
    };
    if !dst_ty.structural_eq(&result_ty) {
        return Err(signature_mismatch());
    }
    let elem = simd_int_elem(&result_ty).ok_or_else(signature_mismatch)?;
    let lanes = lanes.into_iter().map(|bits| scalar(elem, u128::from(bits)));
    Ok(CoreCallValue::Returned(Val::Array(lanes.collect())))
}

pub(super) fn lane(bits: u64) -> Val {
    Val::Scalar(ScalarVal::new(IntWidth::I64, true, u128::from(bits)))
}

pub(super) fn lane_bits(val: &Val) -> Result<u64, FaultDetail> {
    match val {
        Val::Scalar(sv) if sv.width == IntWidth::I64 => Ok(sv.truncated_bits() as u64),
        _ => Err(signature_mismatch()),
    }
}

/// An intrinsic on `__m256i` or `__m512i`, whose lanes are signed 64-bit
/// integers, or `_mm_srli_epi64` on `__m128i`.
fn exec_x86(op: &CoreCallOp, args: &[(Ty, Val)], dst_ty: &Ty) -> Result<Vec<Val>, FaultDetail> {
    let i64_ty = IntTy { width: IntWidth::I64, signed: true };
    let lane_count = match dst_ty {
        Ty::Simd { elem: SimdElemTy::Int(elem), lanes: 4, align_log2: 5 } if *elem == i64_ty => 4,
        Ty::Simd { elem: SimdElemTy::Int(elem), lanes: 8, align_log2: 6 } if *elem == i64_ty => 8,
        Ty::Simd { elem: SimdElemTy::Int(elem), lanes: 2, align_log2: 4 }
            if *elem == i64_ty && matches!(op, CoreCallOp::X86SrliEpi64 { .. }) =>
        {
            2
        }
        _ => return Err(signature_mismatch()),
    };
    let (CoreCallOp::X86Set1Epi32 { ty }
    | CoreCallOp::X86SetEpi64 { ty }
    | CoreCallOp::X86MulEpu32 { ty }
    | CoreCallOp::X86ShuffleEpi32 { ty, .. }
    | CoreCallOp::X86SrliEpi64 { ty, .. }
    | CoreCallOp::X86SlliEpi64 { ty, .. }) = op
    else {
        return Err(signature_mismatch());
    };
    if !ty.structural_eq(dst_ty) || !args.iter().all(|(ty, val)| check_val(val, ty, true)) {
        return Err(signature_mismatch());
    }
    match (op, args) {
        (CoreCallOp::X86Set1Epi32 { .. }, [(Ty::Int(arg_ty), Val::Scalar(sv))])
            if *arg_ty == (IntTy { width: IntWidth::I32, signed: true }) =>
        {
            let dword = sv.truncated_bits() as u64;
            Ok(vec![lane(dword | dword << 32); lane_count])
        }
        // The first argument is the highest lane.
        (CoreCallOp::X86SetEpi64 { .. }, _)
            if args.len() == lane_count
                && args.iter().all(|(ty, _)| ty.structural_eq(&Ty::Int(i64_ty))) =>
        {
            Ok(args.iter().rev().map(|(_, val)| val.clone()).collect())
        }
        (CoreCallOp::X86MulEpu32 { .. }, [lhs, rhs]) => lanes_of(lhs, ty)?
            .iter()
            .zip(lanes_of(rhs, ty)?)
            .map(|(l, r)| {
                let low = |v| lane_bits(v).map(|bits| bits & 0xffff_ffff);
                Ok(lane(low(l)? * low(r)?))
            })
            .collect(),
        (CoreCallOp::X86ShuffleEpi32 { imm, .. }, [arg]) if *imm < 256 => {
            let mut out = Vec::with_capacity(lane_count);
            for [low, high] in lanes_of(arg, ty)?.as_chunks().0 {
                let bits = u128::from(lane_bits(low)?) | u128::from(lane_bits(high)?) << 64;
                let pick = |i: usize| bits >> (32 * (*imm >> (2 * i) & 3)) & 0xffff_ffff;
                out.push(lane((pick(0) | pick(1) << 32) as u64));
                out.push(lane((pick(2) | pick(3) << 32) as u64));
            }
            Ok(out)
        }
        (CoreCallOp::X86SrliEpi64 { imm, .. }, [arg]) if *imm < 256 => {
            shift_lanes(lanes_of(arg, ty)?, |bits| bits.checked_shr(*imm as u32))
        }
        (CoreCallOp::X86SlliEpi64 { imm, .. }, [arg]) if *imm < 256 => {
            shift_lanes(lanes_of(arg, ty)?, |bits| bits.checked_shl(*imm as u32))
        }
        _ => Err(signature_mismatch()),
    }
}

/// Shift every lane; a count of 64 or more clears it.
fn shift_lanes(lanes: &[Val], shift: impl Fn(u64) -> Option<u64>) -> Result<Vec<Val>, FaultDetail> {
    lanes.iter().map(|v| Ok(lane(shift(lane_bits(v)?).unwrap_or(0)))).collect()
}
