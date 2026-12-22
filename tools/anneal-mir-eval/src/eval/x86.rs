// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integer lane operations in execX86V2 and execSimdV2. The captured
//! register representation is four or eight i64 lanes, low lane first.

use super::*;

fn unsupported() -> FaultDetail {
    FaultDetail::unsupported("invalid CoreCallOp arguments or signature")
}

fn bits(value: &Val) -> Result<u64, FaultDetail> {
    let Val::Scalar(v) = value else { return Err(unsupported()) };
    Ok(v.bits as u64)
}

fn lane(n: u64) -> Val {
    Val::Scalar(ScalarVal::new(IntWidth::I64, true, u128::from(n)))
}

pub(super) fn execute(
    op: &CoreCallOp,
    args: &[(Ty, Val)],
    dst: &Ty,
) -> Result<CoreCallValue, FaultDetail> {
    use CoreCallOp::*;
    let Ty::Simd { lanes, .. } = dst else { return Err(unsupported()) };
    if !crate::value::is_x86_vector(dst) || !args.iter().all(|(t, v)| check_val(v, t, true)) {
        return Err(unsupported());
    }
    let result = match (op, args) {
        (X86Set1Epi32 { ty }, [(Ty::Int(IntTy { width: IntWidth::I32, signed: true }), val)])
            if ty == dst =>
        {
            let n = bits(val)?;
            vec![lane(n | (n << 32)); *lanes]
        }
        (X86SetEpi64 { ty }, _)
            if ty == dst
                && args.len() == *lanes
                && args.iter().all(|(t, _)| {
                    matches!(t, Ty::Int(IntTy { width: IntWidth::I64, signed: true }))
                }) =>
        {
            args.iter().rev().map(|(_, v)| v.clone()).collect()
        }
        (
            SimdAdd { ty } | SimdXor { ty } | X86MulEpu32 { ty },
            [(a, Val::Array(xs)), (b, Val::Array(ys))],
        ) if ty == dst && a == ty && b == ty => {
            let mut out = Vec::with_capacity(xs.len());
            for (x, y) in xs.iter().zip(ys) {
                let (x, y) = (bits(x)?, bits(y)?);
                out.push(lane(match op {
                    SimdAdd { .. } => x.wrapping_add(y),
                    SimdXor { .. } => x ^ y,
                    _ => u64::from(x as u32) * u64::from(y as u32),
                }));
            }
            out
        }
        (
            X86ShuffleEpi32 { ty, imm } | X86SrliEpi64 { ty, imm } | X86SlliEpi64 { ty, imm },
            [(t, Val::Array(xs))],
        ) if ty == dst && t == ty && *imm < 256 => {
            let mut out = Vec::with_capacity(xs.len());
            for (i, x) in xs.iter().enumerate() {
                let n = bits(x)?;
                out.push(lane(match op {
                    X86SrliEpi64 { .. } => n.checked_shr(*imm as u32).unwrap_or(0),
                    X86SlliEpi64 { .. } => n.checked_shl(*imm as u32).unwrap_or(0),
                    _ => {
                        // Repeat four two-bit selectors per 128-bit block.
                        let block = i & !1;
                        let select = |word: usize| -> Result<u64, FaultDetail> {
                            let src = (*imm >> (2 * word)) & 3;
                            let pair = bits(&xs[block + src / 2])?;
                            Ok((pair >> (32 * (src % 2))) & 0xffff_ffff)
                        };
                        let lo = 2 * (i % 2);
                        select(lo)? | (select(lo + 1)? << 32)
                    }
                }));
            }
            out
        }
        _ => return Err(unsupported()),
    };
    Ok(CoreCallValue::Returned(Val::Array(result)))
}
