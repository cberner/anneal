// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integer methods of `core::num`, `core::cmp` and `NonZero` in Profile v2,
//! matching `Trusted.MirSemantics.CoreContracts`.

use alloc::{boxed::Box, format, vec, vec::Vec};
use core::cmp::Ordering;

use super::{
    CoreCallValue,
    options_v2::is_option_enum,
    values_v2::{OpResult, int_arg, returned, scalar, signature_mismatch},
};
use crate::{
    ir::{BinOp, CoreCallOp, IntTy, Ty},
    memory::{TargetEndian, decode_uint, encode_uint, layout_of_ty},
    ops::eval_bin_op,
    value::{FaultDetail, ScalarVal, UbClass, Val, check_val},
};

/// Two arguments of integer type `ity`.
fn int_pair(args: &[(Ty, Val)], ity: IntTy) -> Result<(ScalarVal, ScalarVal), FaultDetail> {
    let [lhs, rhs] = args else { return Err(signature_mismatch()) };
    Ok((int_arg(lhs, ity)?, int_arg(rhs, ity)?))
}

/// One argument of integer type `ity`.
fn int_single(args: &[(Ty, Val)], ity: IntTy) -> Result<ScalarVal, FaultDetail> {
    let [arg] = args else { return Err(signature_mismatch()) };
    int_arg(arg, ity)
}

/// An integer and a shift amount.
fn shift_args(args: &[(Ty, Val)], ity: IntTy) -> Result<(ScalarVal, u32), FaultDetail> {
    let [value, amount] = args else { return Err(signature_mismatch()) };
    Ok((int_arg(value, ity)?, int_arg(amount, IntTy::U32)?.bits as u32))
}

fn compare(lhs: ScalarVal, rhs: ScalarVal) -> Ordering {
    if lhs.signed {
        lhs.to_signed_i128().cmp(&rhs.to_signed_i128())
    } else {
        lhs.bits.cmp(&rhs.bits)
    }
}

/// A call that panics in Rust where `Trusted.MirSemantics.corePanicTrap`
/// refuses the program.
fn unmodeled_panic(op: &CoreCallOp) -> FaultDetail {
    FaultDetail::unsupported(format!("the panic of {op:?} is not modeled"))
}

fn saturating(op: &CoreCallOp, ity: IntTy, lhs: ScalarVal, rhs: ScalarVal) -> Val {
    // The result saturates at 128 bits first and then at the width of `ity`.
    if ity.signed {
        let (l, r) = (lhs.to_signed_i128(), rhs.to_signed_i128());
        let exact = match op {
            CoreCallOp::NumSaturatingAdd(_) => l.saturating_add(r),
            CoreCallOp::NumSaturatingSub(_) => l.saturating_sub(r),
            _ => l.saturating_mul(r),
        };
        let max = (ity.width.mask() >> 1) as i128;
        scalar(ity, exact.clamp(-max - 1, max) as u128)
    } else {
        let (l, r) = (lhs.bits, rhs.bits);
        let exact = match op {
            CoreCallOp::NumSaturatingAdd(_) => l.saturating_add(r),
            CoreCallOp::NumSaturatingSub(_) => l.saturating_sub(r),
            _ => l.saturating_mul(r),
        };
        scalar(ity, exact.min(ity.width.mask()))
    }
}

/// Evaluate one integer operation.
pub(super) fn exec_num_op_v2(
    op: &CoreCallOp,
    args: &[(Ty, Val)],
    dst_ty: &Ty,
    endian: TargetEndian,
) -> OpResult {
    let returns =
        |ty: &Ty| if dst_ty.structural_eq(ty) { Ok(()) } else { Err(signature_mismatch()) };
    let unsigned = |ity: IntTy| if ity.signed { Err(signature_mismatch()) } else { Ok(()) };
    match op {
        CoreCallOp::NumIsMultipleOf(ity) => {
            unsigned(*ity)?;
            returns(&Ty::Bool)?;
            let (lhs, rhs) = int_pair(args, *ity)?;
            returned(Val::Bool(lhs.bits.checked_rem(rhs.bits).unwrap_or(lhs.bits) == 0))
        }
        CoreCallOp::NumNextMultipleOf(ity) => {
            unsigned(*ity)?;
            returns(&Ty::Int(*ity))?;
            let (lhs, rhs) = int_pair(args, *ity)?;
            lhs.bits
                .checked_next_multiple_of(rhs.bits)
                .filter(|bits| *bits <= ity.width.mask())
                .map(|bits| CoreCallValue::Returned(scalar(*ity, bits)))
                .ok_or_else(|| unmodeled_panic(op))
        }
        CoreCallOp::NumDivCeil(ity) => {
            unsigned(*ity)?;
            returns(&Ty::Int(*ity))?;
            let (lhs, rhs) = int_pair(args, *ity)?;
            if rhs.bits == 0 {
                return Err(unmodeled_panic(op));
            }
            returned(scalar(*ity, lhs.bits.div_ceil(rhs.bits)))
        }
        CoreCallOp::NumMidpoint(ity) => {
            unsigned(*ity)?;
            returns(&Ty::Int(*ity))?;
            let (lhs, rhs) = int_pair(args, *ity)?;
            // Half of the sum, which may need 129 bits.
            let bits = (lhs.bits & rhs.bits) + ((lhs.bits ^ rhs.bits) >> 1);
            returned(scalar(*ity, bits))
        }
        CoreCallOp::NumCheckedShl(ity) => {
            returns(&Ty::Option { elem: Box::new(Ty::Int(*ity)) })?;
            let (value, amount) = shift_args(args, *ity)?;
            let shifted = (amount < ity.width.bits()).then(|| scalar(*ity, value.bits << amount));
            returned(Val::OptionVal(shifted.map(Box::new)))
        }
        CoreCallOp::NumSaturatingAdd(ity)
        | CoreCallOp::NumSaturatingSub(ity)
        | CoreCallOp::NumSaturatingMul(ity) => {
            returns(&Ty::Int(*ity))?;
            let (lhs, rhs) = int_pair(args, *ity)?;
            returned(saturating(op, *ity, lhs, rhs))
        }
        CoreCallOp::NumWrappingShl(ity) => {
            returns(&Ty::Int(*ity))?;
            let (value, amount) = shift_args(args, *ity)?;
            returned(scalar(*ity, value.bits << (amount % ity.width.bits())))
        }
        CoreCallOp::NumWrappingShr(ity) => {
            returns(&Ty::Int(*ity))?;
            let (value, amount) = shift_args(args, *ity)?;
            let amount = amount % ity.width.bits();
            returned(scalar(
                *ity,
                if ity.signed {
                    (value.to_signed_i128() >> amount) as u128
                } else {
                    value.bits >> amount
                },
            ))
        }
        CoreCallOp::NumLeadingZeros(ity)
        | CoreCallOp::NumTrailingZeros(ity)
        | CoreCallOp::NumCountOnes(ity)
        | CoreCallOp::NumCountZeros(ity) => {
            returns(&Ty::Int(IntTy::U32))?;
            let (bits, width) = (int_single(args, *ity)?.bits, ity.width.bits());
            returned(Val::u32(match op {
                CoreCallOp::NumLeadingZeros(_) => bits.leading_zeros() - (128 - width),
                CoreCallOp::NumTrailingZeros(_) => bits.trailing_zeros().min(width),
                CoreCallOp::NumCountOnes(_) => bits.count_ones(),
                _ => width - bits.count_ones(),
            }))
        }
        CoreCallOp::NumReverseBits(ity) => {
            returns(&Ty::Int(*ity))?;
            let bits = int_single(args, *ity)?.bits;
            returned(scalar(*ity, bits.reverse_bits() >> (128 - ity.width.bits())))
        }
        CoreCallOp::NumToLe(ity)
        | CoreCallOp::NumFromLe(ity)
        | CoreCallOp::NumToBe(ity)
        | CoreCallOp::NumFromBe(ity) => {
            returns(&Ty::Int(*ity))?;
            let bits = int_single(args, *ity)?.bits;
            let order = match op {
                CoreCallOp::NumToLe(_) | CoreCallOp::NumFromLe(_) => TargetEndian::Little,
                _ => TargetEndian::Big,
            };
            let bytes = encode_uint(order, ity.width.byte_size(), bits);
            returned(scalar(*ity, decode_uint(endian, &bytes)))
        }
        CoreCallOp::NumNextPowerOfTwo(ity) => {
            unsigned(*ity)?;
            returns(&Ty::Int(*ity))?;
            int_single(args, *ity)?
                .bits
                .checked_next_power_of_two()
                .filter(|bits| *bits <= ity.width.mask())
                .map(|bits| CoreCallValue::Returned(scalar(*ity, bits)))
                .ok_or_else(|| unmodeled_panic(op))
        }
        CoreCallOp::NumIsPowerOfTwo(ity) => {
            unsigned(*ity)?;
            returns(&Ty::Bool)?;
            returned(Val::Bool(int_single(args, *ity)?.bits.is_power_of_two()))
        }
        CoreCallOp::NumOverflowingAdd(ity)
        | CoreCallOp::NumOverflowingSub(ity)
        | CoreCallOp::NumOverflowingMul(ity) => {
            returns(&Ty::OverflowPair(*ity))?;
            let (lhs, rhs) = int_pair(args, *ity)?;
            let op = match op {
                CoreCallOp::NumOverflowingAdd(_) => BinOp::AddWithOverflow,
                CoreCallOp::NumOverflowingSub(_) => BinOp::SubWithOverflow,
                _ => BinOp::MulWithOverflow,
            };
            returned(eval_bin_op(op, &Val::Scalar(lhs), &Val::Scalar(rhs))?)
        }
        CoreCallOp::CmpMin(ity) | CoreCallOp::CmpMax(ity) => {
            returns(&Ty::Int(*ity))?;
            let (lhs, rhs) = int_pair(args, *ity)?;
            let take_lhs = match op {
                CoreCallOp::CmpMin(_) => compare(lhs, rhs).is_le(),
                _ => compare(lhs, rhs).is_gt(),
            };
            returned(Val::Scalar(if take_lhs { lhs } else { rhs }))
        }
        CoreCallOp::CmpClamp(ity) => {
            returns(&Ty::Int(*ity))?;
            let [value, min, max] = args else { return Err(signature_mismatch()) };
            let (value, min, max) =
                (int_arg(value, *ity)?, int_arg(min, *ity)?, int_arg(max, *ity)?);
            if compare(min, max).is_gt() {
                return Ok(CoreCallValue::Panicked("clamp with min > max"));
            }
            returned(Val::Scalar(if compare(value, min).is_lt() {
                min
            } else if compare(value, max).is_gt() {
                max
            } else {
                value
            }))
        }
        CoreCallOp::NonZeroGet(ity) => {
            returns(&Ty::Int(*ity))?;
            let [(arg_ty @ Ty::NonZero(arg_ity), val)] = args else {
                return Err(signature_mismatch());
            };
            if arg_ity != ity || !check_val(val, arg_ty, true) {
                return Err(signature_mismatch());
            }
            returned(val.clone())
        }
        CoreCallOp::NonZeroNew(ity) => {
            let value = int_single(args, *ity)?;
            if !is_option_enum(dst_ty, &Ty::NonZero(*ity)) || layout_of_ty(dst_ty, true).is_none() {
                return Err(signature_mismatch());
            }
            let fields = if value.bits == 0 { Vec::new() } else { vec![Val::Scalar(value)] };
            let variant = fields.len();
            returned(Val::AdtVal { variant, payload: Box::new(Val::Tuple(fields)) })
        }
        CoreCallOp::NonZeroNewUnchecked(ity) => {
            returns(&Ty::NonZero(*ity))?;
            let value = int_single(args, *ity)?;
            if value.bits == 0 {
                return Err(FaultDetail::undefined_classified(
                    UbClass::InvalidMemoryValue,
                    "NonZero::new_unchecked of zero",
                ));
            }
            returned(Val::Scalar(value))
        }
        _ => Err(signature_mismatch()),
    }
}
