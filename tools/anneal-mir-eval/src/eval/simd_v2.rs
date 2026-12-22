// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Packed-integer core calls of Profile v2: the generic lane-wise operations
//! (`execSimdLanewiseV2`) and the x86 intrinsics that have a model
//! (`execX86V2`), both in `Trusted.MirSemantics.Step.CoreDispatchV2`.
//!
//! The evaluator computes every lane itself. It never executes a vector
//! instruction of the host.

use alloc::{vec, vec::Vec};

use super::CoreCallValue;
use crate::{
    ir::{BinOp, CoreCallOp, IntTy, IntWidth, SimdElemTy, Ty},
    ops::eval_bin_op,
    value::{FaultDetail, ScalarVal, Val, check_val, simd_int_elem},
};

type OpResult = Result<CoreCallValue, FaultDetail>;

fn signature_mismatch() -> FaultDetail {
    FaultDetail::unsupported("vector core call signature is outside the Profile v2 model")
}

/// Evaluate one of the vector operations.
pub(super) fn exec_simd_op_v2(op: &CoreCallOp, args: &[(Ty, Val)], dst_ty: &Ty) -> OpResult {
    let lanes = match op {
        CoreCallOp::SimdAdd { ty } => exec_lanewise(BinOp::Add, ty, args, dst_ty),
        CoreCallOp::SimdSub { ty } => exec_lanewise(BinOp::Sub, ty, args, dst_ty),
        CoreCallOp::SimdMul { ty } => exec_lanewise(BinOp::Mul, ty, args, dst_ty),
        CoreCallOp::SimdAnd { ty } => exec_lanewise(BinOp::BitAnd, ty, args, dst_ty),
        CoreCallOp::SimdOr { ty } => exec_lanewise(BinOp::BitOr, ty, args, dst_ty),
        CoreCallOp::SimdXor { ty } => exec_lanewise(BinOp::BitXor, ty, args, dst_ty),
        _ => exec_x86(op, args, dst_ty),
    }?;
    Ok(CoreCallValue::Returned(Val::Array(lanes)))
}

/// The lanes of an argument whose type is exactly `ty`.
fn lanes_of<'a>(arg: &'a (Ty, Val), ty: &Ty) -> Result<&'a [Val], FaultDetail> {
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

fn lane(bits: u64) -> Val {
    Val::Scalar(ScalarVal::new(IntWidth::I64, true, u128::from(bits)))
}

fn lane_bits(val: &Val) -> Result<u64, FaultDetail> {
    match val {
        Val::Scalar(sv) if sv.width == IntWidth::I64 => Ok(sv.truncated_bits() as u64),
        _ => Err(signature_mismatch()),
    }
}

/// An AVX2 or AVX-512F intrinsic on `__m256i` or `__m512i`, whose lanes are
/// signed 64-bit integers.
fn exec_x86(op: &CoreCallOp, args: &[(Ty, Val)], dst_ty: &Ty) -> Result<Vec<Val>, FaultDetail> {
    let i64_ty = IntTy { width: IntWidth::I64, signed: true };
    let lane_count = match dst_ty {
        Ty::Simd { elem: SimdElemTy::Int(elem), lanes: 4, align_log2: 5 } if *elem == i64_ty => 4,
        Ty::Simd { elem: SimdElemTy::Int(elem), lanes: 8, align_log2: 6 } if *elem == i64_ty => 8,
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
