// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! NEON core calls. `ci/guard_mutation/extract_ir.toml` names these tests.

use super::*;

const fn int(width: IntWidth) -> IntTy {
    IntTy { width, signed: false }
}

fn u64_ty() -> Ty {
    Ty::Int(int(IntWidth::I64))
}

const fn vector(width: IntWidth, lanes: usize, align_log2: u32) -> Ty {
    Ty::Simd { elem: SimdElemTy::Int(int(width)), lanes, align_log2 }
}

const U8X16: Ty = vector(IntWidth::I8, 16, 4);
const U64X2: Ty = vector(IntWidth::I64, 2, 4);
const U32X2: Ty = vector(IntWidth::I32, 2, 3);
const U32X4: Ty = vector(IntWidth::I32, 4, 4);

fn raw(mutability: Mutability, pointee: Ty) -> Ty {
    Ty::RawPtr { mutability, pointee: Box::new(pointee) }
}

fn reference(mutability: Mutability, pointee: Ty) -> Ty {
    Ty::Ref { mutability, pointee: Box::new(pointee) }
}

fn array(elem: Ty, len: usize) -> Ty {
    Ty::Array { elem: Box::new(elem), len }
}

fn block(statements: Vec<Statement>, terminator: Terminator) -> Block {
    Block { statements, terminator, cleanup: false }
}

fn core_call(op: CoreCallOp, args: Vec<Operand>, dst: u32, target: u32) -> Terminator {
    Terminator::CoreCall {
        op,
        args,
        dst: place(dst, vec![]),
        target: Some(target),
        unwind: UnwindAction::Continue,
    }
}

fn assign(local: u32, value: Rvalue) -> Statement {
    Statement::Assign { local, value }
}

/// Whether a body that only makes the call `op(args) -> dst` is valid.
fn admits(op: &CoreCallOp, args: &[Ty], dst: &Ty) -> bool {
    let operands = (1..=args.len() as u32).map(|local| Operand::Copy { local }).collect();
    let locals = std::iter::once(dst).chain(args).cloned().collect();
    let blocks =
        vec![block(vec![], core_call(op.clone(), operands, 0, 1)), block(vec![], Terminator::Ret)];
    Body::try_new(args.len(), false, locals, blocks, "test::neon".into()).is_ok()
}

#[test]
fn neon_register_calls_have_one_signature() {
    use CoreCallOp::*;
    let i32x4 = Ty::Simd {
        elem: SimdElemTy::Int(IntTy { width: IntWidth::I32, signed: true }),
        lanes: 4,
        align_log2: 4,
    };
    for (op, args, dst) in [
        (SimdSplat { ty: U64X2 }, vec![u64_ty()], U64X2),
        (NeonReinterpretU64U8, vec![U8X16], U64X2),
        (NeonReinterpretU32U8, vec![U8X16], U32X4),
        (NeonUzp1U32, vec![U32X4, U32X4], U32X4),
        (NeonUzp2U32, vec![U32X4, U32X4], U32X4),
        (NeonGetLowU32, vec![U32X4], U32X2),
        (NeonMovnU64, vec![U64X2], U32X2),
        (NeonShrnU64 { imm: 1 }, vec![U64X2], U32X2),
        (NeonShrU64 { imm: 1 }, vec![U64X2], U64X2),
        (NeonShlU64 { imm: 1 }, vec![U64X2], U64X2),
        (NeonExtU64 { imm: 1 }, vec![U64X2, U64X2], U64X2),
        (NeonMullU32, vec![U32X2, U32X2], U64X2),
        (NeonMlalU32, vec![U64X2, U32X2, U32X2], U64X2),
        (NeonMlalHighU32, vec![U64X2, U32X4, U32X4], U64X2),
    ] {
        assert!(admits(&op, &args, &dst), "{op:?}");
        // Vary one position at a time, including signedness and alignment
        // changes that preserve the vector's size.
        for other in [
            u32_ty(),
            u64_ty(),
            U8X16,
            U64X2,
            U32X2,
            U32X4,
            i32x4.clone(),
            vector(IntWidth::I32, 4, 3),
            vector(IntWidth::I64, 4, 5),
        ] {
            assert_eq!(admits(&op, &args, &other), other == dst, "{op:?} -> {other:?}");
            for i in 0..args.len() {
                let mut changed = args.clone();
                changed[i] = other.clone();
                assert_eq!(admits(&op, &changed, &dst), other == args[i], "{op:?} {i} {other:?}");
            }
        }
        let extra = [&args[..], &[U64X2]].concat();
        assert!(!admits(&op, &extra, &dst) && !admits(&op, &args[1..], &dst), "{op:?}");
    }
}

#[test]
fn neon_immediates_stay_in_the_range_of_the_intrinsic() {
    use CoreCallOp::{NeonExtU64, NeonShlU64, NeonShrU64, NeonShrnU64};
    let admitted = |op: fn(usize) -> CoreCallOp, args: &[Ty], dst: Ty| -> Vec<usize> {
        (0..=256).filter(|imm| admits(&op(*imm), args, &dst)).collect()
    };
    let range = |first, last| (first..=last).collect::<Vec<usize>>();
    assert_eq!(admitted(|imm| NeonShrnU64 { imm }, &[U64X2], U32X2), range(1, 32));
    assert_eq!(admitted(|imm| NeonShrU64 { imm }, &[U64X2], U64X2), range(1, 64));
    assert_eq!(admitted(|imm| NeonShlU64 { imm }, &[U64X2], U64X2), range(0, 63));
    assert_eq!(admitted(|imm| NeonExtU64 { imm }, &[U64X2, U64X2], U64X2), range(0, 1));
}

#[test]
fn neon_memory_calls_take_a_pointer_to_one_lane() {
    use Mutability::{Mut, Shared};
    let ld1 = |ty| CoreCallOp::NeonLd1 { ty };
    let st1 = |ty| CoreCallOp::NeonSt1 { ty };
    for (lane, vec) in [(u8_ty(), U8X16), (u64_ty(), U64X2)] {
        assert!(admits(&ld1(vec.clone()), &[raw(Shared, lane)], &vec));
    }
    assert!(admits(&st1(U64X2), &[raw(Mut, u64_ty()), U64X2], &Ty::Unit));

    for (label, op, args, dst) in [
        ("load through *mut", ld1(U64X2), vec![raw(Mut, u64_ty())], U64X2),
        ("load through a vector pointer", ld1(U64X2), vec![raw(Shared, U64X2)], U64X2),
        ("load through another lane", ld1(U64X2), vec![raw(Shared, u8_ty())], U64X2),
        ("load another result", ld1(U64X2), vec![raw(Shared, u64_ty())], U8X16),
        ("load no modeled vector", ld1(U32X2), vec![raw(Shared, u32_ty())], U32X2),
        ("store through *const", st1(U64X2), vec![raw(Shared, u64_ty()), U64X2], Ty::Unit),
        ("store through another lane", st1(U64X2), vec![raw(Mut, u8_ty()), U64X2], Ty::Unit),
        ("store another vector", st1(U64X2), vec![raw(Mut, u64_ty()), U8X16], Ty::Unit),
        ("store with a result", st1(U64X2), vec![raw(Mut, u64_ty()), U64X2], U64X2),
        ("store bytes", st1(U8X16), vec![raw(Mut, u8_ty()), U8X16], Ty::Unit),
    ] {
        assert!(!admits(&op, &args, &dst), "{label}");
    }
}

/// The operand rule of the raw-pointer calls: a load or store refuses an
/// argument that is moved in place.
#[test]
fn neon_memory_calls_enforce_move_definitely_disjoint() {
    use Mutability::{Mut, Shared};
    for (op, ptr, value, dst) in [
        (CoreCallOp::NeonLd1 { ty: U64X2 }, raw(Shared, u64_ty()), None, U64X2),
        (CoreCallOp::NeonSt1 { ty: U64X2 }, raw(Mut, u64_ty()), Some(U64X2), Ty::Unit),
    ] {
        let pointer = || place(1, vec![PlaceElem::Field { index: 0, ty: ptr.clone() }]);
        let body = |operand: Operand| {
            let args = std::iter::once(operand)
                .chain(value.as_ref().map(|_| Operand::Move { local: 2 }))
                .collect();
            let mut locals = vec![dst.clone(), Ty::Tuple { fields: vec![ptr.clone()] }];
            locals.extend(value.clone());
            Body::try_new(
                locals.len() - 1,
                false,
                locals,
                vec![
                    block(vec![], core_call(op.clone(), args, 0, 1)),
                    block(vec![], Terminator::Ret),
                ],
                "test::neon".into(),
            )
        };
        body(Operand::CopyPlace { place: pointer() }).unwrap();
        let err = body(Operand::MovePlace { place: pointer() }).unwrap_err();
        assert!(err.contains("projected MovePlace"), "{err}");
    }
}

/// `if cfg!(target_feature = "neon") || detector() { .. }` as the compiler
/// lowers it: block 0 switches on a literal, block 1 calls the detector.
#[test]
fn neon_detector_must_be_dead_code() {
    let bool_const = |value: bool| Rvalue::Use {
        operand: Operand::Constant { ty: Ty::Bool, lit: ConstLit::Scalar { bits: value.into() } },
        with_retag: true,
    };
    let switch = |no, yes| Terminator::SwitchInt {
        operand: Operand::Move { local: 1 },
        targets: vec![(0, no)],
        otherwise: yes,
    };
    let detect = || block(vec![], core_call(CoreCallOp::NeonDetect, vec![], 0, 3));
    let guard = |value, no, yes| block(vec![assign(1, bool_const(value))], switch(no, yes));
    let rest = |to| {
        [
            block(vec![assign(0, bool_const(true))], Terminator::Goto { block: to }),
            block(vec![], Terminator::Ret),
        ]
    };
    let try_new = |blocks: Vec<Block>| {
        let locals = vec![Ty::Bool, Ty::Bool, Ty::Bool];
        Body::try_new(1, false, locals, blocks, "test::neon_detector".into())
    };
    let with_guard = |first: Block, to| try_new([vec![first, detect()], rest(to).into()].concat());

    with_guard(guard(true, 1, 2), 3).unwrap();
    for (label, body) in [
        ("the literal is false", with_guard(guard(false, 1, 2), 3)),
        ("the detector is in the true arm", with_guard(guard(true, 2, 1), 3)),
        ("both arms reach the detector", with_guard(guard(true, 1, 1), 3)),
        ("the condition is a parameter", with_guard(block(vec![], switch(1, 2)), 3)),
        (
            "the literal is in another local",
            with_guard(block(vec![assign(2, bool_const(true))], switch(1, 2)), 3),
        ),
        ("a second edge", with_guard(guard(true, 1, 2), 1)),
        ("an unconditional edge", with_guard(block(vec![], Terminator::Goto { block: 1 }), 3)),
        ("no edge", with_guard(block(vec![], Terminator::Goto { block: 2 }), 3)),
        (
            "the first block",
            // The guard in block 1 would make any other block dead.
            try_new(vec![
                block(vec![], core_call(CoreCallOp::NeonDetect, vec![], 0, 2)),
                guard(true, 0, 2),
                block(vec![], Terminator::Ret),
            ]),
        ),
    ] {
        let err = body.expect_err(label);
        assert!(err.contains("a NEON detector call must be dead code"), "{label}: {err}");
    }

    // Dead code still has the signature `fn() -> bool`.
    for (label, args, dst) in [
        ("an argument", vec![Operand::Copy { local: 2 }], place(0, vec![])),
        ("a result that is no bool", vec![], place(3, vec![])),
    ] {
        let mut call = core_call(CoreCallOp::NeonDetect, args, 0, 3);
        let Terminator::CoreCall { dst: result, .. } = &mut call else { unreachable!() };
        *result = dst;
        let blocks = [vec![guard(true, 1, 2), block(vec![], call)], rest(3).into()].concat();
        let locals = vec![Ty::Bool, Ty::Bool, Ty::Bool, u64_ty()];
        Body::try_new(1, false, locals, blocks, "test::neon_detector".into()).expect_err(label);
    }
}

/// The body of a whole-array load (`Shared`) or store (`Mut`) as the compiler
/// writes it: `(argument count, locals, blocks)`.
fn transfer(m: Mutability, lane: Ty, len: usize, vec: Ty) -> (usize, Vec<Ty>, Vec<Block>) {
    let arr = reference(m, array(lane.clone(), len));
    let slice = reference(m, Ty::Slice { elem: Box::new(lane.clone()) });
    let temps = [raw(m, lane.clone()), slice.clone(), arr.clone()];
    let (args, mut locals) = match m {
        Mutability::Shared => (1, vec![vec.clone(), arr]),
        Mutability::Mut => (2, vec![Ty::Unit, arr, vec.clone()]),
    };
    locals.extend(temps);
    let p = args as u32 + 1;
    let moved = |local| Operand::Move { local };
    let source = match m {
        Mutability::Shared => CoreCallOp::SliceAsPtr { elem: lane },
        Mutability::Mut => CoreCallOp::SliceAsMutPtr { elem: lane },
    };
    let borrow = block(
        vec![
            Statement::StorageLive { local: p + 2 },
            assign(p + 2, Rvalue::Ref { mutability: m, place: place(1, vec![PlaceElem::Deref]) }),
            assign(
                p + 1,
                Rvalue::Cast { cast_kind: CastKind::Unsize, operand: moved(p + 2), ty: slice },
            ),
        ],
        core_call(source, vec![moved(p + 1)], p, 1),
    );
    let access = match m {
        Mutability::Shared => {
            block(vec![], core_call(CoreCallOp::NeonLd1 { ty: vec }, vec![moved(p)], 0, 2))
        }
        Mutability::Mut => {
            locals.push(vec.clone());
            let copy = Rvalue::Use { operand: Operand::Copy { local: 2 }, with_retag: true };
            let args = vec![moved(p), moved(p + 3)];
            block(vec![assign(p + 3, copy)], core_call(CoreCallOp::NeonSt1 { ty: vec }, args, 0, 2))
        }
    };
    (args, locals, vec![borrow, access, block(vec![], Terminator::Ret)])
}

/// `Trusted.MirSemantics.neonArrayAccessV2`: one change to any part of the
/// form makes the body one that mixes a reference with a raw pointer.
#[test]
fn neon_array_access_has_one_form() {
    use Mutability::{Mut, Shared};
    type Transfer = (usize, Vec<Ty>, Vec<Block>);
    let admitted = |(args, locals, blocks): &Transfer| single_array_access(*args, locals, blocks);
    let load = || transfer(Shared, u64_ty(), 2, U64X2);
    let store = || transfer(Mut, u64_ty(), 2, U64X2);

    for (args, locals, blocks) in [transfer(Shared, u8_ty(), 16, U8X16), load(), store()] {
        assert!(single_array_access(args, &locals, &blocks));
        Body::try_new(args, false, locals, blocks, "test::neon_array".into()).unwrap();
    }
    for (label, transfer) in [
        ("a store of bytes", transfer(Mut, u8_ty(), 16, U8X16)),
        ("a vector of no modeled load", transfer(Shared, u32_ty(), 2, U32X2)),
        ("lanes of another size", transfer(Shared, u8_ty(), 16, U64X2)),
        ("a shorter array", transfer(Shared, u64_ty(), 1, U64X2)),
        ("a longer array", transfer(Shared, u64_ty(), 3, U64X2)),
        (
            "signed elements",
            transfer(Shared, Ty::Int(IntTy { width: IntWidth::I64, signed: true }), 2, U64X2),
        ),
    ] {
        assert!(!admitted(&transfer), "{label}");
    }

    type Edit = fn(&mut Transfer);
    let load_edits: [(&str, Edit); 10] = [
        ("a further local", |t| t.1.push(Ty::Unit)),
        ("a cleanup block", |t| t.2[1].cleanup = true),
        ("a further use of the reference", |t| {
            let again = t.2[0].statements[1].clone();
            t.2[0].statements.push(again);
        }),
        ("another place to borrow", |t| {
            t.2[0].statements[1] = assign(
                4,
                Rvalue::Ref { mutability: Shared, place: place(4, vec![PlaceElem::Deref]) },
            );
        }),
        ("a pointer from another call", |t| {
            t.2[0].terminator =
                core_call(CoreCallOp::SliceAsMutPtr { elem: u64_ty() }, vec![], 2, 1);
        }),
        ("a statement before the load", |t| {
            t.2[1].statements.push(assign(
                2,
                Rvalue::Use { operand: Operand::Copy { local: 2 }, with_retag: true },
            ));
        }),
        ("a load of another type", |t| {
            let load = CoreCallOp::NeonLd1 { ty: U8X16 };
            t.2[1].terminator = core_call(load, vec![Operand::Move { local: 2 }], 0, 2);
        }),
        ("a load through another local", |t| {
            let load = CoreCallOp::NeonLd1 { ty: U64X2 };
            t.2[1].terminator = core_call(load, vec![Operand::Move { local: 1 }], 0, 2);
        }),
        ("a statement after the load", |t| {
            let borrow = t.2[0].statements[1].clone();
            t.2[2].statements.push(borrow);
        }),
        ("no return", |t| t.2[2].terminator = Terminator::Unreachable),
    ];
    let store_edits: [(&str, Edit); 4] = [
        ("a result", |t| t.1[0] = U64X2),
        ("a store of the parameter itself", |t| {
            t.2[1].statements.clear();
            let args = vec![Operand::Move { local: 3 }, Operand::Move { local: 2 }];
            t.2[1].terminator = core_call(CoreCallOp::NeonSt1 { ty: U64X2 }, args, 0, 2);
        }),
        ("no copy of the parameter", |t| t.2[1].statements.clear()),
        ("the cast of the four-block form", |t| {
            let cast = CoreCallOp::PtrCast { mutability: Mut };
            let block = block(vec![], core_call(cast, vec![Operand::Move { local: 3 }], 3, 2));
            t.2.insert(1, block);
        }),
    ];
    for (label, edit, mut transfer) in load_edits
        .into_iter()
        .map(|(label, edit)| (label, edit, load()))
        .chain(store_edits.into_iter().map(|(label, edit)| (label, edit, store())))
    {
        edit(&mut transfer);
        assert!(!admitted(&transfer), "{label}");
        let (args, locals, blocks) = transfer;
        Body::try_new(args, false, locals, blocks, "test::neon_array".into()).expect_err(label);
    }
}
