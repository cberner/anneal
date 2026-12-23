// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! x86 intrinsics on bytes and masks, matching
//! `Trusted.MirSemantics.execX86OpV2` in `Trusted.MirSemantics.X86Ops`.

use alloc::vec::Vec;

use super::{
    CoreCallValue, MoveTracker,
    simd_v2::{lane, lane_bits, lanes_of, signature_mismatch},
};
use crate::{
    ir::{IntTy, IntWidth, Mutability, Ty, X86Op, X86Vector},
    memory::{MemPlace, MemoryState},
    target::TargetLayout,
    value::{AllocByte, FaultDetail, PtrVal, ScalarVal, UbClass, Val, check_val},
};

const fn int(width: IntWidth, signed: bool) -> Ty {
    Ty::Int(IntTy { width, signed })
}

/// The bytes of a vector argument, lowest first.
fn bytes(arg: &(Ty, Val), vector: X86Vector) -> Result<Vec<u8>, FaultDetail> {
    let mut out = Vec::new();
    for lane in lanes_of(arg, &vector.ty())? {
        out.extend(lane_bits(lane)?.to_le_bytes());
    }
    Ok(out)
}

/// An integer argument of exactly this type.
fn integer(arg: &(Ty, Val), width: IntWidth, signed: bool) -> Result<u64, FaultDetail> {
    match arg {
        (ty, val @ Val::Scalar(sv))
            if ty.structural_eq(&int(width, signed)) && check_val(val, ty, true) =>
        {
            Ok(sv.truncated_bits() as u64)
        }
        _ => Err(signature_mismatch()),
    }
}

/// A pointer argument to `i8`.
fn byte_ptr(arg: &(Ty, Val), wanted: Mutability) -> Result<PtrVal, FaultDetail> {
    match arg {
        (ty @ Ty::RawPtr { mutability, pointee }, val @ Val::Ptr(p))
            if *mutability == wanted
                && pointee.structural_eq(&int(IntWidth::I8, true))
                && check_val(val, ty, true) =>
        {
            Ok(*p)
        }
        _ => Err(signature_mismatch()),
    }
}

/// `Trusted.MirSemantics.x86ElementPlace`, which wraps at the width of the
/// target's pointers.
fn element_place(p: PtrVal, i: usize) -> Result<MemPlace, FaultDetail> {
    let Some(alloc_id) = p.alloc_id else {
        return Err(FaultDetail::undefined_classified(
            UbClass::NullOrNoProvPtrAccess,
            "masked vector access through a pointer without an allocation",
        ));
    };
    let offset = p.offset_bytes.wrapping_add(i as u64) & TargetLayout::current().usize_max();
    Ok(MemPlace { alloc_id, offset })
}

/// `Trusted.MirSemantics.x86AffineByte`. `row` has the 8 bytes of the matrix.
fn affine_byte(row: &[u8], src: u8, imm: usize) -> u8 {
    (0..8).fold(0, |out, i| {
        let parity = (row[7 - i] & src).count_ones() as u8 & 1;
        out | (parity ^ (imm >> i & 1) as u8) << i
    })
}

/// Evaluate one of the intrinsics.
pub(super) fn exec_x86_op_v2(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    op: &X86Op,
    args: &[(Ty, Val)],
    dst_ty: &Ty,
) -> Result<CoreCallValue, FaultDetail> {
    use X86Vector::{M128i, M256i, M512i};
    // The vector type and bytes of the result.
    let (vector, out): (X86Vector, Vec<u8>) = match (op, args) {
        (X86Op::Set1Epi8 { vector }, [a]) => {
            let Ty::Simd { lanes, .. } = vector.ty() else { return Err(signature_mismatch()) };
            (*vector, alloc::vec![integer(a, IntWidth::I8, true)? as u8; 8 * lanes])
        }
        (X86Op::ShuffleEpi8 { vector }, [a, b]) => {
            let (a, b) = (bytes(a, *vector)?, bytes(b, *vector)?);
            let pick = |(i, index): (usize, &u8)| match index {
                0..=127 => a[16 * (i / 16) + usize::from(index % 16)],
                128.. => 0,
            };
            (*vector, b.iter().enumerate().map(pick).collect())
        }
        (X86Op::Mm256AndnotSi256, [a, b]) => {
            let (a, b) = (bytes(a, M256i)?, bytes(b, M256i)?);
            (M256i, a.iter().zip(&b).map(|(a, b)| !a & b).collect())
        }
        (X86Op::Mm256CmpeqEpi8, [a, b]) => {
            let (a, b) = (bytes(a, M256i)?, bytes(b, M256i)?);
            (M256i, a.iter().zip(&b).map(|(a, b)| if a == b { 255 } else { 0 }).collect())
        }
        (X86Op::Mm512BroadcastI32x4, [a]) => (M512i, bytes(a, M128i)?.repeat(4)),
        (X86Op::Mm512MaskzMovEpi8, [k, a]) => {
            let k = integer(k, IntWidth::I64, false)?;
            let keep = |(i, byte): (usize, &u8)| if k >> i & 1 == 1 { *byte } else { 0 };
            (M512i, bytes(a, M512i)?.iter().enumerate().map(keep).collect())
        }
        (X86Op::Mm512Gf2p8affineEpi64Epi8 { imm }, [x, a]) if *imm < 256 => {
            let (x, a) = (bytes(x, M512i)?, bytes(a, M512i)?);
            let byte = |(i, x): (usize, &u8)| affine_byte(&a[i / 8 * 8..][..8], *x, *imm);
            (M512i, x.iter().enumerate().map(byte).collect())
        }
        // Read an unaligned `i8` for every bit of the mask, lowest first.
        (X86Op::Mm512MaskzLoaduEpi8, [k, p]) => {
            let k = integer(k, IntWidth::I64, false)?;
            let p = byte_ptr(p, Mutability::Shared)?;
            let mut out = alloc::vec![0; 64];
            for (i, byte) in out.iter_mut().enumerate().filter(|(i, _)| k >> i & 1 == 1) {
                let place = element_place(p, i)?;
                *byte = match mem.read_bytes(place, 1, 0)?[..] {
                    [AllocByte::Init { byte, prov: None }] => byte,
                    [AllocByte::Uninit] => {
                        return Err(FaultDetail::undefined_classified(
                            moved.as_view().uninit_deref(place, 1),
                            "masked load of an uninitialized byte",
                        ));
                    }
                    _ => {
                        return Err(FaultDetail::unsupported(
                            "masked load cannot read bytes of a pointer",
                        ));
                    }
                };
            }
            (M512i, out)
        }
        (X86Op::Mm512MaskStoreuEpi8, [p, k, a]) => {
            let p = byte_ptr(p, Mutability::Mut)?;
            let k = integer(k, IntWidth::I64, false)?;
            let a = bytes(a, M512i)?;
            if *dst_ty != Ty::Unit {
                return Err(signature_mismatch());
            }
            for (i, &byte) in a.iter().enumerate().filter(|(i, _)| k >> i & 1 == 1) {
                let place = element_place(p, i)?;
                mem.write_bytes(place, 0, &[AllocByte::Init { byte, prov: None }])?;
                moved.clear_bytes_span(place, 1);
            }
            return Ok(CoreCallValue::Returned(Val::Unit));
        }
        (X86Op::Bextr2U32, [a, control]) => {
            let a = integer(a, IntWidth::I32, false)?;
            let control = integer(control, IntWidth::I32, false)?;
            if !dst_ty.structural_eq(&int(IntWidth::I32, false)) {
                return Err(signature_mismatch());
            }
            let (start, len) = (control as u8, (control >> 8) as u8);
            let field = a.checked_shr(start.into()).unwrap_or(0);
            let mask = 1_u64.checked_shl(len.into()).map_or(u64::MAX, |bit| bit - 1);
            let field = ScalarVal::new(IntWidth::I32, false, u128::from(field & mask));
            return Ok(CoreCallValue::Returned(Val::Scalar(field)));
        }
        _ => return Err(signature_mismatch()),
    };
    if !dst_ty.structural_eq(&vector.ty()) {
        return Err(signature_mismatch());
    }
    let lanes = out.as_chunks().0.iter().map(|bytes| lane(u64::from_le_bytes(*bytes)));
    Ok(CoreCallValue::Returned(Val::Array(lanes.collect())))
}
