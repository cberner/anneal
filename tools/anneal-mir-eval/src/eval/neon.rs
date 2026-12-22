// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Unsigned lane operations in execNeonValueV2 and the AArch64 transfer casts.

use super::*;
use crate::ir::{NeonOp, SimdElemTy};

fn unsupported() -> FaultDetail {
    FaultDetail::unsupported("invalid NEON arguments or signature")
}

fn vector(width: IntWidth) -> Ty {
    Ty::Simd {
        elem: SimdElemTy::Int(IntTy { width, signed: false }),
        lanes: if width == IntWidth::I8 { 16 } else { 2 },
        align_log2: if width == IntWidth::I32 { 3 } else { 4 },
    }
}

pub(super) fn transfer(op: NeonOp) -> bool {
    matches!(op, NeonOp::LoadBytes | NeonOp::LoadWords | NeonOp::StoreWords)
}

pub(super) fn cast_transfer(
    op: NeonOp,
    args: &[(Ty, Val)],
) -> Result<(CoreCallOp, Vec<(Ty, Val)>), FaultDetail> {
    let [(Ty::RawPtr { mutability, pointee }, Val::Ptr(ptr)), rest @ ..] = args else {
        return Err(unsupported());
    };
    let width = if op == NeonOp::LoadBytes { IntWidth::I8 } else { IntWidth::I64 };
    if **pointee != Ty::Int(IntTy { width, signed: false }) {
        return Err(unsupported());
    }
    let ty = vector(width);
    let new_ptr = Ty::RawPtr { mutability: *mutability, pointee: Box::new(ty.clone()) };
    let arg = (new_ptr, Val::Ptr(*ptr));
    match (op, mutability, rest) {
        (NeonOp::LoadBytes | NeonOp::LoadWords, Mutability::Shared, []) => {
            Ok((CoreCallOp::PtrReadUnaligned { mutability: *mutability, ty }, vec![arg]))
        }
        (NeonOp::StoreWords, Mutability::Mut, [value]) => {
            Ok((CoreCallOp::PtrWriteUnaligned { ty }, vec![arg, value.clone()]))
        }
        _ => Err(unsupported()),
    }
}

pub(super) fn execute(
    op: &CoreCallOp,
    args: &[(Ty, Val)],
    dst: &Ty,
) -> Result<CoreCallValue, FaultDetail> {
    use CoreCallOp::{Neon, SimdAdd, SimdSplat, SimdXor};
    use NeonOp::*;
    let Some(int) = crate::value::vector_lane(dst) else { return Err(unsupported()) };
    if int.signed || !args.iter().all(|(ty, v)| check_val(v, ty, true)) {
        return Err(unsupported());
    }
    let bytes = vector(IntWidth::I8);
    let halves = vector(IntWidth::I32);
    let words = vector(IntWidth::I64);
    let get = |arg: usize, lane: usize| -> Result<u64, FaultDetail> {
        let Some((_, Val::Array(v))) = args.get(arg) else { return Err(unsupported()) };
        let Some(Val::Scalar(n)) = v.get(lane) else { return Err(unsupported()) };
        Ok(n.bits as u64)
    };
    let Ty::Simd { lanes, .. } = dst else { return Err(unsupported()) };
    let mut out = Vec::with_capacity(*lanes);
    for i in 0..*lanes {
        let n = match (op, args) {
            (SimdSplat { ty }, [(Ty::Int(t), Val::Scalar(n))]) if ty == dst && *t == int => {
                n.bits as u64
            }
            (SimdAdd { ty } | SimdXor { ty }, [(a, _), (b, _)])
                if ty == dst && a == ty && b == ty =>
            {
                let (x, y) = (get(0, i)?, get(1, i)?);
                if matches!(op, SimdAdd { .. }) { x.wrapping_add(y) } else { x ^ y }
            }
            (Neon { op: Reinterpret }, [(t, _)]) if *dst == words && *t == bytes => {
                let mut lane = [0; 8];
                for (j, b) in lane.iter_mut().enumerate() {
                    *b = get(0, 8 * i + j)? as u8;
                }
                u64::from_le_bytes(lane)
            }
            (Neon { op: Extract { n } }, [(a, _), (b, _)])
                if *dst == words && *a == words && *b == words && *n < 2 =>
            {
                get((i + n) / 2, (i + n) % 2)?
            }
            (Neon { op: MulLong }, [(a, _), (b, _)])
                if *dst == words && *a == halves && *b == halves =>
            {
                get(0, i)? * get(1, i)?
            }
            (Neon { op: MulAddLong }, [(t, _), (a, _), (b, _)])
                if *dst == words && *t == words && *a == halves && *b == halves =>
            {
                get(0, i)?.wrapping_add(get(1, i)? * get(2, i)?)
            }
            (Neon { op }, [(t, _)]) if *t == words => match *op {
                Narrow if *dst == halves => get(0, i)?,
                ShiftNarrow { n: n @ 1..=32 } if *dst == halves => get(0, i)? >> n,
                ShiftLeft { n: n @ 0..=63 } if *dst == words => get(0, i)? << n,
                ShiftRight { n: n @ 1..=64 } if *dst == words => {
                    get(0, i)?.checked_shr(n as u32).unwrap_or(0)
                }
                _ => return Err(unsupported()),
            },
            _ => return Err(unsupported()),
        };
        out.push(Val::Scalar(ScalarVal::new(int.width, false, n.into())));
    }
    Ok(CoreCallValue::Returned(Val::Array(out)))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn immediate_bounds_and_lane_order() {
        let words = vector(IntWidth::I64);
        let pair = |x, y| Val::Array(vec![Val::u64(x), Val::u64(y)]);
        let a = (words.clone(), pair(7, u64::MAX));
        let b = (words.clone(), pair(13, 0));
        let run = |op, args: &[_]| {
            execute(&CoreCallOp::Neon { op }, args, &words).map(|v| match v {
                CoreCallValue::Returned(v) => v,
                _ => panic!("unexpected non-returning arithmetic operation"),
            })
        };
        let one = core::slice::from_ref(&a);
        assert_eq!(run(NeonOp::ShiftRight { n: 64 }, one).unwrap(), pair(0, 0));
        assert!(run(NeonOp::ShiftRight { n: 0 }, one).is_err());
        assert!(run(NeonOp::ShiftLeft { n: 64 }, one).is_err());
        let args = [a, b];
        assert_eq!(run(NeonOp::Extract { n: 1 }, &args).unwrap(), pair(u64::MAX, 13));
        assert!(run(NeonOp::Extract { n: 2 }, &args).is_err());
        assert!(run(NeonOp::MulLong, &args).is_err());
    }
}
