// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Fixed-width integer vectors and the closed array transfer accepted
//! by Trusted.MirSemantics.singleArrayAccessV2.

use CoreCallOp::*;

use super::*;
use crate::ir::{NeonOp, SimdElemTy};

fn operations(block: &Block) -> Vec<&Statement> {
    block
        .statements
        .iter()
        .filter(|s| !matches!(s, Statement::StorageDead { .. } | Statement::StorageLive { .. }))
        .collect()
}

fn transfer<'a>(
    block: &'a Block,
    inputs: &[u32],
    output: u32,
    next: u32,
) -> Option<&'a CoreCallOp> {
    let Terminator::CoreCall {
        op,
        args,
        dst,
        target: Some(target),
        unwind: UnwindAction::Continue,
    } = &block.terminator
    else {
        return None;
    };
    (dst.local == output
        && dst.projection.is_empty()
        && *target == next
        && args.len() == inputs.len()
        && args.iter().zip(inputs).all(|(a, i)| a.as_place() == Some((*i, &[], true))))
    .then_some(op)
}

pub(super) fn single_access(b: &Body) -> bool {
    let (borrow, cast, access, done) = match b.blocks.as_slice() {
        [borrow, cast, access, done] => (borrow, Some(cast), access, done),
        [borrow, access, done] => (borrow, None, access, done),
        _ => return false,
    };
    let [ret, array @ Ty::Ref { mutability: m, pointee }, rest @ ..] = b.local_tys.as_slice()
    else {
        return false;
    };
    let Ty::Array { elem, .. } = pointee.as_ref() else { return false };
    if !matches!(**elem, Ty::Int(_))
        || b.blocks.iter().any(|bb| bb.cleanup)
        || !operations(done).is_empty()
        || !matches!(done.terminator, Terminator::Ret)
        || cast.is_some_and(|c| !operations(c).is_empty())
    {
        return false;
    }
    let (value, temps) = match (m, rest, b.arg_count) {
        (Mutability::Shared, temps, 1) => (ret, temps),
        (Mutability::Mut, [v, temps @ .., copy], 2) if *ret == Ty::Unit && v == copy => (v, temps),
        _ => return false,
    };
    let raw = |ty: &Ty| Ty::RawPtr { mutability: *m, pointee: Box::new(ty.clone()) };
    let slice = Ty::Ref { mutability: *m, pointee: Box::new(Ty::Slice { elem: elem.clone() }) };
    let p = b.arg_count as u32 + 1;
    let scalar_ptr = p + u32::from(cast.is_some());
    let mut expected = Vec::new();
    if let Some(bb) = cast {
        if transfer(bb, &[scalar_ptr], p, 2) != Some(&PtrCast { mutability: *m }) {
            return false;
        }
        expected.push(raw(value));
    }
    expected.extend([raw(elem), slice.clone(), array.clone()]);
    let Some(layout) = layout_of_ty(value, true) else { return false };
    if !matches!(value, Ty::Int(_) | Ty::Simd { .. })
        || temps != expected
        || !layout_of_ty(pointee, true).is_some_and(|a| a.size > 0 && a.size == layout.size)
    {
        return false;
    }
    let stmts = operations(borrow);
    let [a, b] = stmts.as_slice() else { return false };
    let slice_ptr = scalar_ptr + 1;
    let tmp = scalar_ptr + 2;
    if !matches!(a.as_assign(), Some((i,[],Rvalue::Ref{mutability,place}))
        if i==tmp && mutability==m && place.local==1 && place.projection==[ProjectionElem::Deref])
        || !matches!(b.as_assign(), Some((i,[],Rvalue::Cast{cast_kind:CastKind::Unsize,operand,ty}))
        if i==slice_ptr && operand.as_place()==Some((tmp,&[],true)) && *ty==slice)
    {
        return false;
    }
    let use_stmts = operations(access);
    let next = if cast.is_some() { 3 } else { 2 };
    let access_op = match (m, cast) {
        (Mutability::Shared, Some(_)) => PtrReadUnaligned { mutability: *m, ty: value.clone() },
        (Mutability::Mut, Some(_)) => PtrWriteUnaligned { ty: value.clone() },
        (Mutability::Shared, None) if **elem == BYTE && *value == BYTES => {
            Neon { intrinsic: NeonOp::LoadU8 }
        }
        (Mutability::Shared, None) if **elem == WORD && *value == WORDS => {
            Neon { intrinsic: NeonOp::LoadU64 }
        }
        (Mutability::Mut, None) if **elem == WORD && *value == WORDS => {
            Neon { intrinsic: NeonOp::StoreU64 }
        }
        _ => return false,
    };
    match m {
        Mutability::Shared => {
            transfer(borrow, &[slice_ptr], scalar_ptr, 1)
                == Some(&SliceAsPtr { elem: *elem.clone() })
                && use_stmts.is_empty()
                && transfer(access, &[p], 0, next) == Some(&access_op)
        }
        Mutability::Mut => {
            transfer(borrow, &[slice_ptr], scalar_ptr, 1)
                == Some(&SliceAsMutPtr { elem: *elem.clone() })
                && matches!(use_stmts.as_slice(),[s] if matches!(s.as_assign(),Some((i,[],Rvalue::Use{operand,..})) if i==tmp+1 && operand.as_place()==Some((2,&[],false))))
                && transfer(access, &[p, tmp + 1], 0, next) == Some(&access_op)
        }
    }
}

fn bad() -> FaultDetail {
    FaultDetail::unsupported("invalid integer vector operation")
}

pub(super) fn execute(
    op: &CoreCallOp,
    args: &[(Ty, Val)],
    dst: &Ty,
) -> Result<CoreCallValue, FaultDetail> {
    let Ty::Simd { lanes, .. } = dst else { return Err(bad()) };
    if !is_supported_v2_local_ty(dst) {
        return Err(bad());
    }
    if matches!(dst, Ty::Simd { elem: SimdElemTy::Int(IntTy { signed: false, .. }), .. }) {
        return neon_arithmetic(op, args, dst);
    }
    let words = |(t, v): &(Ty, Val)| -> Result<Vec<u64>, FaultDetail> {
        let Val::Array(vs) = v else { return Err(bad()) };
        if t != dst || !check_val(v, t, true) {
            return Err(bad());
        }
        vs.iter()
            .map(|x| match x {
                Val::Scalar(i) => Ok(i.bits as u64),
                _ => Err(bad()),
            })
            .collect()
    };
    let result: Vec<u64> = match (op, args) {
        (X86SetEpi64 { ty }, values) if ty == dst && values.len() == *lanes => values
            .iter()
            .rev()
            .map(|(t, v)| match (t, v) {
                (Ty::Int(IntTy { width: IntWidth::I64, signed: true }), Val::Scalar(x)) => {
                    Ok(x.bits as u64)
                }
                _ => Err(bad()),
            })
            .collect::<Result<_, _>>()?,
        (
            X86Set1Epi32 { ty },
            [(Ty::Int(IntTy { width: IntWidth::I32, signed: true }), Val::Scalar(x))],
        ) if ty == dst => vec![u64::from(x.bits as u32) * 0x100000001; *lanes],
        (SimdXor { ty } | SimdAdd { ty } | X86MulEpu32 { ty }, [a, b]) if ty == dst => words(a)?
            .into_iter()
            .zip(words(b)?)
            .map(|(x, y)| match op {
                SimdXor { .. } => x ^ y,
                SimdAdd { .. } => x.wrapping_add(y),
                _ => u64::from(x as u32) * u64::from(y as u32),
            })
            .collect(),
        (X86SrliEpi64 { ty, imm } | X86SlliEpi64 { ty, imm }, [a]) if ty == dst && *imm <= 255 => {
            words(a)?
                .into_iter()
                .map(|x| {
                    if matches!(op, X86SrliEpi64 { .. }) {
                        x.checked_shr(*imm as u32)
                    } else {
                        x.checked_shl(*imm as u32)
                    }
                    .unwrap_or(0)
                })
                .collect()
        }
        (X86ShuffleEpi32 { ty, imm }, [a]) if ty == dst && *imm <= 255 => {
            let mut data = words(a)?;
            for pair in data.chunks_exact_mut(2) {
                let block = u128::from(pair[0]) | (u128::from(pair[1]) << 64);
                let lane = |i: usize| u64::from((block >> (32 * ((imm >> (2 * i)) & 3))) as u32);
                pair[0] = lane(0) | (lane(1) << 32);
                pair[1] = lane(2) | (lane(3) << 32);
            }
            data
        }
        _ => return Err(bad()),
    };
    Ok(CoreCallValue::Returned(Val::Array(
        result
            .into_iter()
            .map(|v| Val::Scalar(ScalarVal::new(IntWidth::I64, true, u128::from(v))))
            .collect(),
    )))
}

const fn unsigned(width: IntWidth, lanes: usize, align_log2: u32) -> Ty {
    Ty::Simd { elem: SimdElemTy::Int(IntTy { width, signed: false }), lanes, align_log2 }
}

const BYTES: Ty = unsigned(IntWidth::I8, 16, 4);
const WORDS: Ty = unsigned(IntWidth::I64, 2, 4);
const HALVES: Ty = unsigned(IntWidth::I32, 2, 3);
const WORD: Ty = Ty::Int(IntTy { width: IntWidth::I64, signed: false });

// The stdarch wrappers take a pointer to the scalar and perform the
// vector pointer cast internally. Keep the original pointer value.
pub(super) fn neon_transfer(
    op: NeonOp,
    args: &[(Ty, Val)],
) -> Result<(CoreCallOp, Vec<(Ty, Val)>), FaultDetail> {
    let (elem, ty, mutability) = match op {
        NeonOp::LoadU8 => (BYTE, BYTES, Mutability::Shared),
        NeonOp::LoadU64 => (WORD, WORDS, Mutability::Shared),
        NeonOp::StoreU64 => (WORD, WORDS, Mutability::Mut),
        _ => return Err(bad()),
    };
    let Some((t, Val::Ptr(_))) = args.first() else { return Err(bad()) };
    if !matches!(t,Ty::RawPtr{mutability:m,pointee} if *m==mutability && **pointee==elem) {
        return Err(bad());
    }
    let mut cast = args.to_vec();
    cast[0].0 = Ty::RawPtr { mutability, pointee: Box::new(ty.clone()) };
    let transfer = match (mutability, args.len()) {
        (Mutability::Mut, 2) => PtrWriteUnaligned { ty },
        (Mutability::Shared, 1) => PtrReadUnaligned { ty, mutability },
        _ => return Err(bad()),
    };
    Ok((transfer, cast))
}

fn neon_arithmetic(
    op: &CoreCallOp,
    args: &[(Ty, Val)],
    dst: &Ty,
) -> Result<CoreCallValue, FaultDetail> {
    use NeonOp::*;
    if !args.iter().all(|(t, v)| check_val(v, t, true)) {
        return Err(bad());
    }
    let lanes = |(t, v): &(Ty, Val), expected: &Ty| -> Result<Vec<u64>, FaultDetail> {
        if t != expected {
            return Err(bad());
        }
        let Val::Array(vs) = v else { return Err(bad()) };
        vs.iter()
            .map(|v| match v {
                Val::Scalar(n) => Ok(n.bits as u64),
                _ => Err(bad()),
            })
            .collect()
    };
    let parts: Vec<u64> = match (op, args) {
        (
            SimdSplat { ty },
            [(Ty::Int(IntTy { width: IntWidth::I32, signed: false }), Val::Scalar(n))],
        ) if *dst == HALVES && ty == dst => vec![n.bits as u64; 2],
        (SimdAdd { ty }, [a, b]) if ty == dst && *dst == WORDS => {
            lanes(a, dst)?.into_iter().zip(lanes(b, dst)?).map(|(x, y)| x.wrapping_add(y)).collect()
        }
        (SimdXor { ty }, [a, b]) if ty == dst && (*dst == WORDS || *dst == BYTES) => {
            lanes(a, dst)?.into_iter().zip(lanes(b, dst)?).map(|(x, y)| x ^ y).collect()
        }
        (Neon { intrinsic: Reinterpret }, [a]) if *dst == WORDS => lanes(a, &BYTES)?
            .chunks_exact(8)
            .map(|chunk| chunk.iter().rev().fold(0, |acc, &b| acc << 8 | b))
            .collect(),
        (Neon { intrinsic: Extract { imm } }, [a, b]) if *imm < 2 && *dst == WORDS => {
            lanes(a, &WORDS)?.into_iter().chain(lanes(b, &WORDS)?).skip(*imm).take(2).collect()
        }
        (Neon { intrinsic: Narrow }, [a]) if *dst == HALVES => {
            lanes(a, &WORDS)?.into_iter().map(|v| u64::from(v as u32)).collect()
        }
        (Neon { intrinsic: ShrNarrow { imm } }, [a])
            if (1..=32).contains(imm) && *dst == HALVES =>
        {
            lanes(a, &WORDS)?.into_iter().map(|v| u64::from((v >> imm) as u32)).collect()
        }
        (Neon { intrinsic: Shr { imm } }, [a]) if (1..=64).contains(imm) && *dst == WORDS => {
            lanes(a, &WORDS)?.into_iter().map(|v| v.checked_shr(*imm as u32).unwrap_or(0)).collect()
        }
        (Neon { intrinsic: Shl { imm } }, [a]) if *imm < 64 && *dst == WORDS => {
            lanes(a, &WORDS)?.into_iter().map(|v| v << imm).collect()
        }
        (Neon { intrinsic: MulLong | MulAddLong }, _) if *dst == WORDS => {
            let (a, b, c) = match (op, args) {
                (Neon { intrinsic: MulLong }, [a, b]) => (a, b, vec![0; 2]),
                (Neon { intrinsic: MulAddLong }, [c, a, b]) => (a, b, lanes(c, &WORDS)?),
                _ => return Err(bad()),
            };
            lanes(a, &HALVES)?
                .into_iter()
                .zip(lanes(b, &HALVES)?)
                .zip(c)
                .map(|((x, y), z)| z.wrapping_add(x * y))
                .collect()
        }
        _ => return Err(bad()),
    };
    let Ty::Simd { elem: SimdElemTy::Int(t), .. } = dst else { return Err(bad()) };
    Ok(CoreCallValue::Returned(Val::Array(
        parts
            .into_iter()
            .map(|v| Val::Scalar(ScalarVal::new(t.width, false, u128::from(v))))
            .collect(),
    )))
}
