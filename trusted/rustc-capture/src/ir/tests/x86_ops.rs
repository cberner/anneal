// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! x86 intrinsics. `ci/guard_mutation/extract_ir.toml` names these tests. The
//! types of each call are those of `library/stdarch/crates/core_arch/src/x86*`
//! in `rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`.

use super::*;
use crate::ir::{X86Op, X86Vector};

const fn int(width: IntWidth, signed: bool) -> Ty {
    Ty::Int(IntTy { width, signed })
}

const fn vector(lanes: usize, align_log2: u32) -> Ty {
    let elem = SimdElemTy::Int(IntTy { width: IntWidth::I64, signed: true });
    Ty::Simd { elem, lanes, align_log2 }
}

const XMM: Ty = vector(2, 4);
const YMM: Ty = vector(4, 5);
const ZMM: Ty = vector(8, 6);
const I8: Ty = int(IntWidth::I8, true);
const U32: Ty = int(IntWidth::I32, false);
const U64: Ty = int(IntWidth::I64, false);

fn raw(mutability: Mutability, pointee: Ty) -> Ty {
    Ty::RawPtr { mutability, pointee: Box::new(pointee) }
}

/// Validate a body that only makes the call `op(args) -> dst`.
fn validate(
    op: &CoreCallOp,
    operands: Vec<Operand>,
    args: &[Ty],
    dst: &Ty,
) -> Result<Body, String> {
    let locals = std::iter::once(dst).chain(args).cloned().collect();
    let call = Terminator::CoreCall {
        op: op.clone(),
        args: operands,
        dst: place(0, vec![]),
        target: Some(1),
        unwind: UnwindAction::Continue,
    };
    let block = |terminator| Block { statements: vec![], terminator, cleanup: false };
    let blocks = vec![block(call), block(Terminator::Ret)];
    Body::try_new(args.len(), false, locals, blocks, "test::x86".into())
}

fn admits(op: &CoreCallOp, args: &[Ty], dst: &Ty) -> bool {
    let operands = (1..=args.len() as u32).map(|local| Operand::Copy { local }).collect();
    validate(op, operands, args, dst).is_ok()
}

const fn x86(op: X86Op) -> CoreCallOp {
    CoreCallOp::X86 { op }
}

/// Every operation with its signature in `stdarch` and its term in Lean.
fn signatures() -> Vec<(X86Op, Vec<Ty>, Ty, &'static str)> {
    use X86Op::*;
    use X86Vector::{M128i, M256i, M512i};
    let (load, store) = (raw(Mutability::Shared, I8), raw(Mutability::Mut, I8));
    vec![
        (Set1Epi8 { vector: M128i }, vec![I8], XMM, "(.set1Epi8 .m128i)"),
        (Set1Epi8 { vector: M256i }, vec![I8], YMM, "(.set1Epi8 .m256i)"),
        (Set1Epi8 { vector: M512i }, vec![I8], ZMM, "(.set1Epi8 .m512i)"),
        (ShuffleEpi8 { vector: M128i }, vec![XMM, XMM], XMM, "(.shuffleEpi8 .m128i)"),
        (ShuffleEpi8 { vector: M256i }, vec![YMM, YMM], YMM, "(.shuffleEpi8 .m256i)"),
        (ShuffleEpi8 { vector: M512i }, vec![ZMM, ZMM], ZMM, "(.shuffleEpi8 .m512i)"),
        (Mm256AndnotSi256, vec![YMM, YMM], YMM, ".mm256AndnotSi256"),
        (Mm256CmpeqEpi8, vec![YMM, YMM], YMM, ".mm256CmpeqEpi8"),
        (Mm512BroadcastI32x4, vec![XMM], ZMM, ".mm512BroadcastI32x4"),
        (Mm512MaskzMovEpi8, vec![U64, ZMM], ZMM, ".mm512MaskzMovEpi8"),
        (
            Mm512Gf2p8affineEpi64Epi8 { imm: 99 },
            vec![ZMM, ZMM],
            ZMM,
            "(.mm512Gf2p8affineEpi64Epi8 99)",
        ),
        (Mm512MaskzLoaduEpi8, vec![U64, load], ZMM, ".mm512MaskzLoaduEpi8"),
        (Mm512MaskStoreuEpi8, vec![store, U64, ZMM], Ty::Unit, ".mm512MaskStoreuEpi8"),
        (Bextr2U32, vec![U32, U32], U32, ".bextr2U32"),
    ]
}

#[test]
fn x86_calls_have_one_signature() {
    let others = [
        XMM,
        YMM,
        ZMM,
        I8,
        U32,
        U64,
        int(IntWidth::I8, false),
        int(IntWidth::I32, true),
        int(IntWidth::I64, true),
        raw(Mutability::Shared, I8),
        raw(Mutability::Mut, I8),
        raw(Mutability::Shared, ZMM),
        Ty::Unit,
    ];
    for (op, args, dst, lean) in signatures() {
        assert_eq!(op.lean(), lean);
        let op = x86(op);
        assert!(admits(&op, &args, &dst), "{op:?}");
        for other in &others {
            assert_eq!(admits(&op, &args, other), *other == dst, "{op:?} -> {other:?}");
            for i in 0..args.len() {
                let mut changed = args.clone();
                changed[i] = other.clone();
                assert_eq!(admits(&op, &changed, &dst), *other == args[i], "{op:?} {i} {other:?}");
            }
        }
        let extra = [&args[..], &args[..1]].concat();
        assert!(!admits(&op, &extra, &dst) && !admits(&op, &args[1..], &dst), "{op:?}");
    }
}

#[test]
fn x86_immediates_have_eight_bits() {
    let affine = |imm| x86(X86Op::Mm512Gf2p8affineEpi64Epi8 { imm });
    let shift = |imm| CoreCallOp::X86SrliEpi64 { ty: XMM, imm };
    for imm in [0, 1, 64, 255, 256, 257, 512] {
        assert_eq!(admits(&affine(imm), &[ZMM, ZMM], &ZMM), imm < 256, "{imm}");
        assert_eq!(admits(&shift(imm), &[XMM], &XMM), imm < 256, "{imm}");
    }
}

/// `_mm_srli_epi64` is the only modeled operation on 64-bit lanes of `__m128i`.
#[test]
fn x86_lane_operations_need_a_modeled_width() {
    use CoreCallOp::*;
    let i64_ty = int(IntWidth::I64, true);
    for (ty, narrow) in [(XMM, true), (YMM, false), (ZMM, false), (vector(4, 4), true)] {
        let Ty::Simd { lanes, .. } = ty else { unreachable!() };
        let imm = 1;
        for (op, args) in [
            (X86MulEpu32 { ty: ty.clone() }, vec![ty.clone(), ty.clone()]),
            (X86Set1Epi32 { ty: ty.clone() }, vec![int(IntWidth::I32, true)]),
            (X86SetEpi64 { ty: ty.clone() }, vec![i64_ty.clone(); lanes]),
            (X86SlliEpi64 { ty: ty.clone(), imm }, vec![ty.clone()]),
            (X86ShuffleEpi32 { ty: ty.clone(), imm }, vec![ty.clone()]),
        ] {
            assert_eq!(admits(&op, &args, &ty), !narrow, "{op:?}");
        }
        let shift = X86SrliEpi64 { ty: ty.clone(), imm };
        assert_eq!(admits(&shift, &[ty.clone()], &ty), !narrow || ty == XMM, "{shift:?}");
    }
}

/// Lean refuses a masked access that moves an argument out of a field, because
/// the call would work on the memory of the caller.
#[test]
fn x86_masked_accesses_take_whole_locals() {
    for (op, args, dst, _) in signatures() {
        let memory = op.accesses_memory();
        assert_eq!(memory, args.iter().any(|ty| matches!(ty, Ty::RawPtr { .. })), "{op:?}");
        let pair = |ty: &Ty| Ty::Tuple { fields: vec![ty.clone(), Ty::Bool] };
        let mut locals = args.clone();
        let last = args.len() - 1;
        locals[last] = pair(&args[last]);
        let field =
            |local| place(local, vec![PlaceElem::Field { index: 0, ty: args[last].clone() }]);
        for (operand, admitted) in [
            (Operand::CopyPlace { place: field(args.len() as u32) }, true),
            (Operand::MovePlace { place: field(args.len() as u32) }, !memory),
        ] {
            let mut operands: Vec<_> =
                (1..=last as u32).map(|local| Operand::Copy { local }).collect();
            operands.push(operand);
            let body = validate(&x86(op.clone()), operands, &locals, &dst);
            assert_eq!(body.is_ok(), admitted, "{op:?}: {:?}", body.err());
        }
    }
}
