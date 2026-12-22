// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Regression tests for the Profile v2 calls used by the SIMD helpers.

use super::*;
use crate::{Allocation, NeonOp, SimdElemTy, StructLayout, StructTy};

const LE: TargetEndian = TargetEndian::Little;
const BYTE: Ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
const SIZE: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });

fn ptr(offset_bytes: u64) -> PtrVal {
    PtrVal { alloc_id: Some(1), offset_bytes, width: IntWidth::Isize }
}

fn reference(mutability: Mutability, pointee: Ty) -> Ty {
    Ty::Ref { mutability, pointee: Box::new(pointee) }
}

fn slice(mutability: Mutability) -> Ty {
    reference(mutability, Ty::Slice { elem: Box::new(BYTE) })
}

fn structure(fields: Vec<Ty>, field_offsets: Vec<usize>, size: usize) -> Ty {
    Ty::Struct(StructTy {
        layout: StructLayout { id: 1, size, align_log2: 3, field_offsets },
        fields,
    })
}

fn memory(n: usize) -> MemoryState {
    MemoryState::new(
        2,
        vec![Allocation {
            alloc_id: 1,
            align_log2: 3,
            mutability: Mutability::Mut,
            live: true,
            bytes: (0..n).map(|i| AllocByte::Init { byte: i as u8, prov: None }).collect(),
        }],
    )
}

fn call(mem: &mut MemoryState, op: CoreCallOp, args: &[(Ty, Val)], dst: &Ty) -> Val {
    let mut moved = MoveTracker { locals: &mut BTreeSet::new(), bytes: &mut BTreeSet::new() };
    let result = exec_core_call_op(None, mem, &mut moved, &op, args, dst, LE).unwrap();
    let CoreCallValue::Returned(v) = result else { panic!("unexpected panic in {op:?}") };
    v
}

fn moved(local: u32) -> Operand {
    Operand::Move { local, projection: vec![] }
}

#[test]
fn private_iterator_state_cannot_be_projected_copied_or_embedded() {
    use Mutability::Shared;
    let cursor = structure(vec![slice(Shared)], vec![0], 16);
    let cfg = EvalConfig::profile_v2(LE);
    let mut body = Body {
        arg_count: 1,
        is_unsafe: false,
        target_feature: None,
        identity: "cursor".into(),
        local_tys: vec![slice(Shared), slice(Shared), cursor.clone(), cursor.clone()],
        blocks: vec![
            Block {
                statements: vec![],
                terminator: Terminator::CoreCall {
                    op: CoreCallOp::SliceIter,
                    args: vec![moved(1)],
                    dst: Place::local(2),
                    target: Some(1),
                    unwind: UnwindAction::Continue,
                },
                cleanup: false,
            },
            Block { statements: vec![], terminator: Terminator::Ret, cleanup: false },
        ],
    };
    let assign = |local, operand| Statement::Assign {
        local,
        projection: vec![],
        value: Rvalue::Use { operand, with_retag: false },
    };
    body.blocks[1].statements = vec![assign(3, moved(2))];
    validate_body_entry(&body, &cfg).unwrap();
    for stmt in [
        assign(3, Operand::Copy { local: 2, projection: vec![] }),
        assign(
            0,
            Operand::Copy {
                local: 2,
                projection: vec![ProjectionElem::Field { field_idx: 0, ty: slice(Shared) }],
            },
        ),
    ] {
        body.blocks[1].statements = vec![stmt];
        assert_eq!(validate_body_entry(&body, &cfg).unwrap_err().kind, FaultKind::Unsupported);
    }
    body.blocks[1].statements.clear();
    body.local_tys[3] = Ty::Tuple { fields: vec![cursor] };
    assert!(!iterator::uses_valid(&body));
}

#[test]
fn core_call_admission_distinguishes_indirect_arguments_from_destinations() {
    let locals = [
        LocalSlot::Immediate { val: None },
        LocalSlot::Immediate { val: None },
        LocalSlot::Indirect { place: MemPlace { alloc_id: 1, offset: 0 } },
    ];
    for (op, in_place) in [
        (CoreCallOp::RangeNext, true),
        (CoreCallOp::SliceNext, true),
        (CoreCallOp::SliceCopyFromSlice { elem: BYTE }, true),
        (CoreCallOp::PtrCast { mutability: Mutability::Shared }, false),
        (CoreCallOp::SliceAsPtr { elem: BYTE }, false),
        (CoreCallOp::SliceAsMutPtr { elem: BYTE }, false),
    ] {
        let ok = |arg, dst| {
            core_call_operands_admitted_v2(&locals, &op, &[moved(arg)], &Place::local(dst))
        };
        assert!(ok(1, 0), "{op:?}");
        assert!(!ok(1, 1), "{op:?}");
        assert!(!ok(1, 2), "{op:?}");
        assert_eq!(ok(2, 0), in_place, "{op:?}");
    }
}

#[test]
fn unsize_checks_the_allocation_and_reference_permissions() {
    let unsize = |source, target, size, p| {
        let ty = reference(source, Ty::Array { elem: Box::new(BYTE), len: 4 });
        let dst = slice(target);
        let cast = Rvalue::Cast { cast_kind: CastKind::Unsize, operand: moved(0), ty: dst.clone() };
        let mut moved = MoveTracker { locals: &mut BTreeSet::new(), bytes: &mut BTreeSet::new() };
        let mut locals = [LocalSlot::Immediate { val: Some(Val::Ptr(p)) }];
        eval_rvalue_v2(&[ty], &mut locals, &mut moved, &mut memory(size), &dst, &cast, LE)
    };
    use Mutability::{Mut, Shared};
    assert_eq!(unsize(Mut, Shared, 4, ptr(0)).unwrap(), Val::SlicePtr { ptr: ptr(0), len: 4 });
    for err in [
        unsize(Shared, Mut, 4, ptr(0)),
        unsize(Shared, Shared, 3, ptr(0)),
        unsize(Shared, Shared, 4, PtrVal { alloc_id: Some(2), ..ptr(0) }),
    ] {
        assert_eq!(err.unwrap_err().kind, FaultKind::Undefined);
    }
}

#[test]
fn range_next_preserves_padding_and_provenance_on_untouched_fields() {
    let out = Ty::Option { elem: Box::new(SIZE) };
    let reversed =
        structure(vec![structure(vec![SIZE, SIZE, Ty::Bool], vec![8, 0, 16], 24)], vec![8], 32);
    let normal = Ty::Range { elem: Box::new(SIZE) };
    for (ty, lo, hi, changed, expected) in
        [(normal, 2, 5, 0, 2), (reversed.clone(), 2, 5, 8, 5), (reversed, 2, 2, 24, 2)]
    {
        let mut mem = memory(48);
        let rev = matches!(ty, Ty::Struct(_));
        let bytes = &mut mem.allocations[0].bytes;
        bytes.fill(AllocByte::Init { byte: 0, prov: Some(1) });
        bytes[8 + if rev { 16 } else { 0 }] = AllocByte::Init { byte: lo, prov: Some(1) };
        bytes[16] = AllocByte::Init { byte: hi, prov: Some(1) };
        let mut after = bytes.clone();
        let len = if lo == hi { 1 } else { 8 };
        after[8 + changed..8 + changed + len].fill(AllocByte::Init { byte: 0, prov: None });
        after[8 + changed] = AllocByte::Init {
            byte: if lo == hi {
                1
            } else if rev {
                hi - 1
            } else {
                lo + 1
            },
            prov: None,
        };
        let args = [(reference(Mutability::Mut, ty), Val::Ptr(ptr(8)))];
        assert_eq!(
            call(&mut mem, CoreCallOp::RangeNext, &args, &out),
            Val::OptionVal(Some(Box::new(Val::usize_val(expected))))
        );
        assert_eq!(mem.allocations[0].bytes, after);
        if lo == hi {
            assert_eq!(call(&mut mem, CoreCallOp::RangeNext, &args, &out), Val::OptionVal(None));
            assert_eq!(mem.allocations[0].bytes, after);
        }
    }
}

#[test]
fn slice_copy_and_iterator_advance_use_the_selected_bytes() {
    use Mutability::{Mut, Shared};
    let mut mem = memory(32);
    let src = Val::SlicePtr { ptr: ptr(4), len: 3 };
    let dst = Val::SlicePtr { ptr: ptr(0), len: 3 };
    let copy = CoreCallOp::SliceCopyFromSlice { elem: BYTE };
    let source = (slice(Shared), src.clone());
    assert_eq!(call(&mut mem, copy, &[(slice(Mut), dst), source.clone()], &Ty::Unit), Val::Unit);
    assert_eq!(mem.allocations[0].bytes[..3], mem.allocations[0].bytes[4..7]);

    let cursor = structure(vec![slice(Shared)], vec![0], 16);
    let iter = call(&mut mem, CoreCallOp::SliceIter, &[source], &cursor);
    assert_eq!(iter, Val::Tuple(vec![src]));
    let place = MemPlace { alloc_id: 1, offset: 16 };
    store_indirect(&mut mem, LE, &cursor, place, &iter, true).unwrap();
    let args = [(reference(Mut, cursor.clone()), Val::Ptr(ptr(16)))];
    let out = Ty::Option { elem: Box::new(reference(Shared, BYTE)) };
    for n in 4..7 {
        assert_eq!(
            call(&mut mem, CoreCallOp::SliceNext, &args, &out),
            Val::OptionVal(Some(Box::new(Val::Ptr(ptr(n)))))
        );
    }
    assert_eq!(call(&mut mem, CoreCallOp::SliceNext, &args, &out), Val::OptionVal(None));
    assert_eq!(
        load_indirect(&mem, LE, &cursor, place, true).unwrap(),
        Some(Val::Tuple(vec![Val::SlicePtr { ptr: ptr(7), len: 0 }]))
    );
}

fn vector(width: IntWidth, signed: bool, lanes: usize, align_log2: u32) -> Ty {
    Ty::Simd { elem: SimdElemTy::Int(IntTy { width, signed }), lanes, align_log2 }
}

#[test]
fn x86_shuffle_multiply_and_shift_respect_lane_boundaries() {
    let mut mem = memory(0);
    for (lanes, align) in [(4, 5), (8, 6)] {
        let ty = vector(IntWidth::I64, true, lanes, align);
        let reg =
            |f: fn(i64) -> i64| Val::Array((0..lanes as i64).map(|i| Val::i64(f(i))).collect());
        let x = (ty.clone(), reg(|i| (1 << 32) | i));
        let y = (ty.clone(), reg(|_| -1));
        let mul = CoreCallOp::X86MulEpu32 { ty: ty.clone() };
        assert_eq!(call(&mut mem, mul, &[x.clone(), y], &ty), reg(|i| i * 0xffff_ffff));
        let shuffle = CoreCallOp::X86ShuffleEpi32 { ty: ty.clone(), imm: 0x4e };
        assert_eq!(
            call(&mut mem, shuffle, core::slice::from_ref(&x), &ty),
            reg(|i| (1 << 32) | (i ^ 1))
        );
        let shift = CoreCallOp::X86SrliEpi64 { ty: ty.clone(), imm: 64 };
        assert_eq!(call(&mut mem, shift, &[x], &ty), reg(|_| 0));
    }
}

#[test]
fn neon_reinterpret_narrow_and_multiply_add_use_unsigned_lanes() {
    let mut mem = memory(0);
    let bytes = vector(IntWidth::I8, false, 16, 4);
    let halves = vector(IntWidth::I32, false, 2, 3);
    let words = vector(IntWidth::I64, false, 2, 4);
    let neon = |op| CoreCallOp::Neon { op };
    let x = Val::Array((0..16).map(Val::u8).collect());
    assert_eq!(
        call(&mut mem, neon(NeonOp::Reinterpret), &[(bytes, x)], &words),
        Val::Array(vec![Val::u64(0x0706050403020100), Val::u64(0x0f0e0d0c0b0a0908)])
    );
    let acc = (words.clone(), Val::Array(vec![Val::u64(u64::MAX), Val::u64(3 << 32 | 5)]));
    let low = call(&mut mem, neon(NeonOp::Narrow), core::slice::from_ref(&acc), &halves);
    let high =
        call(&mut mem, neon(NeonOp::ShiftNarrow { n: 32 }), core::slice::from_ref(&acc), &halves);
    let a = (halves.clone(), low);
    let b = (halves, high);
    let product = u64::from(u32::MAX).pow(2);
    assert_eq!(
        call(&mut mem, neon(NeonOp::MulLong), &[a.clone(), b.clone()], &words),
        Val::Array(vec![Val::u64(product), Val::u64(15)])
    );
    assert_eq!(
        call(&mut mem, neon(NeonOp::MulAddLong), &[acc, a, b], &words),
        Val::Array(vec![Val::u64(product - 1), Val::u64(3 << 32 | 20)])
    );
}

#[test]
fn marked_load_requires_the_exact_single_access_body() {
    use Mutability::Shared;
    let ty = vector(IntWidth::I8, false, 16, 4);
    let array = reference(Shared, Ty::Array { elem: Box::new(BYTE), len: 16 });
    let raw = Ty::RawPtr { mutability: Shared, pointee: Box::new(BYTE) };
    let load = CoreCallOp::Neon { op: NeonOp::LoadBytes };
    let assign = |local, value| Statement::Assign { local, projection: vec![], value };
    let transfer = |op, src, dst, target| Terminator::CoreCall {
        op,
        args: vec![moved(src)],
        dst: Place::local(dst),
        target: Some(target),
        unwind: UnwindAction::Continue,
    };
    let mut body = Body {
        arg_count: 1,
        is_unsafe: false,
        target_feature: None,
        identity: "load".into(),
        local_tys: vec![ty.clone(), array.clone(), raw.clone(), slice(Shared), array],
        blocks: vec![
            Block {
                statements: vec![
                    assign(
                        4,
                        Rvalue::Ref {
                            mutability: Shared,
                            place: Place { local: 1, projection: vec![ProjectionElem::Deref] },
                        },
                    ),
                    assign(
                        3,
                        Rvalue::Cast {
                            cast_kind: CastKind::Unsize,
                            operand: moved(4),
                            ty: slice(Shared),
                        },
                    ),
                ],
                terminator: transfer(CoreCallOp::SliceAsPtr { elem: BYTE }, 3, 2, 1),
                cleanup: false,
            },
            Block {
                statements: vec![],
                terminator: transfer(load.clone(), 2, 0, 2),
                cleanup: false,
            },
            Block { statements: vec![], terminator: Terminator::Ret, cleanup: false },
        ],
    };
    let mut mem = memory(16);
    mem.allocations[0].bytes[15] = AllocByte::Init { byte: 15, prov: Some(1) };
    let args = [(raw, Val::Ptr(ptr(0)))];
    let read = |body: Option<&Body>| {
        let mut moved = MoveTracker { locals: &mut BTreeSet::new(), bytes: &mut BTreeSet::new() };
        exec_core_call_op(body, &mut mem.clone(), &mut moved, &load, &args, &ty, LE)
    };
    let expected = Val::Array((0..16).map(Val::u8).collect());
    assert!(matches!(read(Some(&body)), Ok(CoreCallValue::Returned(v)) if v == expected));
    assert!(matches!(read(None), Err(e) if e.kind == FaultKind::Unsupported));
    body.blocks[2].statements.push(Statement::Nop);
    assert!(matches!(read(Some(&body)), Err(e) if e.kind == FaultKind::Unsupported));
    body.blocks[2].statements.clear();
    body.local_tys[1] = reference(Shared, Ty::Array { elem: Box::new(BYTE), len: 15 });
    assert!(!array_access::single_access(&body));
}

#[test]
fn x86_set_add_and_shift_wrap_in_each_lane() {
    let ty = vector(IntWidth::I64, true, 4, 5);
    let mut mem = memory(0);
    let set = CoreCallOp::X86SetEpi64 { ty: ty.clone() };
    let i64_ty = Ty::Int(IntTy { width: IntWidth::I64, signed: true });
    let inputs = [3, 2, 1, 0].map(|i| (i64_ty.clone(), Val::i64(i)));
    let x = call(&mut mem, set, &inputs, &ty);
    let broadcast = CoreCallOp::X86Set1Epi32 { ty: ty.clone() };
    let i32_ty = Ty::Int(IntTy { width: IntWidth::I32, signed: true });
    let y = call(&mut mem, broadcast, &[(i32_ty, Val::i32(-1))], &ty);
    let add = CoreCallOp::SimdAdd { ty: ty.clone() };
    let sum = call(&mut mem, add, &[(ty.clone(), x), (ty.clone(), y)], &ty);
    let shift = CoreCallOp::X86SlliEpi64 { ty: ty.clone(), imm: 1 };
    assert_eq!(
        call(&mut mem, shift, &[(ty.clone(), sum)], &ty),
        Val::Array([-2, 0, 2, 4].map(Val::i64).to_vec())
    );
}

#[test]
fn neon_word_transfer_preserves_the_rest_of_the_allocation() {
    let mut mem = memory(24);
    let words = vector(IntWidth::I64, false, 2, 4);
    let raw = |mutability| Ty::RawPtr {
        mutability,
        pointee: Box::new(Ty::Int(IntTy { width: IntWidth::I64, signed: false })),
    };
    let vals = Val::Array(vec![Val::u64(7), Val::u64(u64::MAX)]);
    let mut expected = mem.allocations[0].bytes.clone();
    for (b, byte) in expected[4..20].iter_mut().zip(7u64.to_le_bytes().into_iter().chain([255; 8]))
    {
        *b = AllocByte::Init { byte, prov: None };
    }
    let args = [(raw(Mutability::Mut), Val::Ptr(ptr(4))), (words.clone(), vals.clone())];
    let store = CoreCallOp::Neon { op: NeonOp::StoreWords };
    assert_eq!(call(&mut mem, store, &args, &Ty::Unit), Val::Unit);
    assert_eq!(mem.allocations[0].bytes, expected);
    let load = CoreCallOp::Neon { op: NeonOp::LoadWords };
    assert_eq!(call(&mut mem, load, &[(raw(Mutability::Shared), Val::Ptr(ptr(4)))], &words), vals);
}

#[test]
fn chunk_references_preserve_offsets_and_reject_short_inputs() {
    let mut mem = memory(8);
    let chunk = reference(Mutability::Shared, Ty::Array { elem: Box::new(BYTE), len: 4 });
    let out = Ty::Option { elem: Box::new(chunk) };
    let tail = CoreCallOp::SliceLastChunk { elem: BYTE, len: 4 };
    let input = |len| [(slice(Mutability::Shared), Val::SlicePtr { ptr: ptr(1), len })];
    assert_eq!(
        call(&mut mem, tail.clone(), &input(7), &out),
        Val::OptionVal(Some(Box::new(Val::Ptr(ptr(4)))))
    );
    assert_eq!(call(&mut mem, tail, &input(3), &out), Val::OptionVal(None));
}

#[test]
fn aggregate_writes_cannot_clobber_later_operands() {
    let array = Ty::Array { elem: Box::new(BYTE), len: 2 };
    let pair = structure(vec![BYTE, BYTE], vec![0, 1], 8);
    let config = EvalConfig::profile_v2(LE);
    for (ty, input) in [
        (array, Val::Array(vec![Val::u8(1), Val::u8(2)])),
        (pair, Val::Tuple(vec![Val::u8(1), Val::u8(2)])),
    ] {
        for indirect in [false, true] {
            for index in [0, 1] {
                let copy = |elem| Operand::Copy { local: 1, projection: vec![elem] };
                let value = if matches!(ty, Ty::Array { .. }) {
                    Rvalue::AggregateArray {
                        elem_ty: BYTE,
                        elems: vec![
                            copy(ProjectionElem::ConstantIndex {
                                offset: 1,
                                min_length: 2,
                                from_end: false,
                            }),
                            copy(ProjectionElem::Index { local: 2 }),
                        ],
                    }
                } else {
                    let field = |field_idx| copy(ProjectionElem::Field { field_idx, ty: BYTE });
                    Rvalue::AggregateStruct {
                        ty: ty.clone(),
                        fields: vec![field(1), field(index as u32)],
                    }
                };
                let body = Body {
                    arg_count: 2,
                    is_unsafe: false,
                    target_feature: None,
                    identity: "aggregate".into(),
                    local_tys: vec![Ty::Unit, ty.clone(), SIZE],
                    blocks: vec![Block {
                        statements: vec![Statement::Assign { local: 1, projection: vec![], value }],
                        terminator: Terminator::Ret,
                        cleanup: false,
                    }],
                };
                let program = Program {
                    scope: crate::Scope::Crate,
                    bodies: vec![body],
                    entry_def_id: 0,
                    pointer_width_bits: 64,
                    mir_profile_version: 2,
                    panic: PanicStrategy::Unwind,
                    has_local_panic_handler: false,
                    overflow_checks: true,
                };
                let args = [input.clone(), Val::usize_val(index)];
                let mut state = MachineState::init(&program, 0, &args, &config).unwrap();
                if indirect {
                    state.force_allocation(&program, 1, &config).unwrap();
                }
                let before = state.clone();
                let result = state.step(&program, &config);
                // Writing field 0 would change a later read of field 0.
                // For indirect structs Lean treats even the first write
                // as a write to the whole destination.
                if index == 0 || (indirect && matches!(ty, Ty::Struct(_))) {
                    assert!(
                        matches!(result, StepOutcome::Fault(ref e)
                        if e.kind == FaultKind::Unsupported),
                        "{result:?}"
                    );
                    assert_eq!(state.frames, before.frames);
                    assert_eq!(state.mem, before.mem);
                } else {
                    assert!(matches!(result, StepOutcome::Stepped { .. }), "{result:?}");
                }
            }
        }
    }
}
