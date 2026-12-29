// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.
//! Core calls and aggregates of Profile v2 one at a time: values, panics,
//! undefined behavior, and signatures outside the model.
//!
//! `xxh3_profile_v2.rs` runs the same operations in captured bodies, mostly on
//! inputs that succeed.

#![deny(unsafe_code)]

use anneal_mir_eval::{
    AllocByte, Allocation, CallerMemory, CaptureInput, CaptureTarget, EvalConfig, FaultKind, IntTy,
    IntWidth, Mutability, Outcome, PtrVal, ScalarVal, SimdElemTy, TargetLayout, TerminalOut, Ty,
    UbClass, Val, eval_body_with_caller_mem,
};
use serde_json::{Value, json};

#[path = "profile_v2_core_ops/bytes.rs"]
mod bytes;
#[path = "profile_v2_core_ops/calls.rs"]
mod calls;
#[path = "profile_v2_core_ops/cursors.rs"]
mod cursors;
#[path = "profile_v2_core_ops/indirect_calls.rs"]
mod indirect_calls;
#[path = "profile_v2_core_ops/iterator_maps.rs"]
mod iterator_maps;
#[path = "profile_v2_core_ops/iterators.rs"]
mod iterators;
#[path = "profile_v2_core_ops/library_ops.rs"]
mod library_ops;
#[path = "profile_v2_core_ops/neon.rs"]
mod neon;
#[path = "profile_v2_core_ops/ownership.rs"]
mod ownership;
#[path = "profile_v2_core_ops/ref_holders.rs"]
mod ref_holders;
#[path = "profile_v2_core_ops/references_and_admission.rs"]
mod references_and_admission;
#[path = "profile_v2_core_ops/schema_walk.rs"]
mod schema_walk;
#[path = "profile_v2_core_ops/slice_sort.rs"]
mod slice_sort;
#[path = "profile_v2_core_ops/targets.rs"]
mod targets;
#[path = "profile_v2_core_ops/union_parts.rs"]
mod union_parts;
#[path = "profile_v2_core_ops/vec_ops.rs"]
mod vec_ops;
#[path = "profile_v2_core_ops/x86_dispatch.rs"]
mod x86_dispatch;
#[cfg(target_arch = "x86_64")]
#[allow(unsafe_code)]
#[path = "profile_v2_core_ops/x86_hardware.rs"]
mod x86_hardware;
#[path = "profile_v2_core_ops/x86_ops.rs"]
mod x86_ops;

const SHARED: Mutability = Mutability::Shared;
const MUT: Mutability = Mutability::Mut;
const X86_64: &str = "x86_64-unknown-linux-gnu";
const BIG_ENDIAN: &str = "aarch64_be-unknown-linux-gnu";
const ARMV7: &str = "armv7-unknown-linux-gnueabihf";
const MSP430: &str = "msp430-none-elf";

/// What a run did, without the fault text.
#[derive(Clone, Debug, PartialEq)]
enum Got {
    Returned(Val),
    Unwound,
    Aborted,
    Undefined(Option<UbClass>),
    Unsupported,
}
use Got::{Aborted, Returned, Undefined, Unsupported, Unwound};

const fn int(width: IntWidth, signed: bool) -> Ty {
    Ty::Int(IntTy { width, signed })
}
const U8: Ty = int(IntWidth::I8, false);
const U16: Ty = int(IntWidth::I16, false);
const U32: Ty = int(IntWidth::I32, false);
const U64: Ty = int(IntWidth::I64, false);
const USIZE: Ty = int(IntWidth::Isize, false);

fn array(elem: Ty, len: u64) -> Ty {
    Ty::Array { elem: Box::new(elem), len }
}

fn slice(elem: Ty) -> Ty {
    Ty::Slice { elem: Box::new(elem) }
}

fn reference(mutability: Mutability, pointee: Ty) -> Ty {
    Ty::Ref { mutability, pointee: Box::new(pointee) }
}

fn raw(mutability: Mutability, pointee: Ty) -> Ty {
    Ty::RawPtr { mutability, pointee: Box::new(pointee) }
}

fn option(elem: Ty) -> Ty {
    Ty::Option { elem: Box::new(elem) }
}

fn tuple(fields: &[Ty]) -> Ty {
    Ty::Tuple { fields: fields.to_vec() }
}

fn range(elem: Ty) -> Ty {
    Ty::Range { elem: Box::new(elem) }
}

/// A struct whose fields have the given offsets.
fn strukt(id: u32, size: u64, align_log2: u32, fields: &[(u64, Ty)]) -> Ty {
    let (offsets, tys): (Vec<u64>, Vec<Ty>) = fields.iter().cloned().unzip();
    let layout =
        json!({ "id": id, "size": size, "align_log2": align_log2, "field_offsets": offsets });
    ty(json!({ "kind": "struct", "layout": layout, "fields": tys }))
}

/// `shape` as an iterator of the standard library. Capture gives it an id that
/// a struct of a crate cannot have.
fn iterator(shape: Ty) -> Ty {
    let Ty::Struct(mut shape) = shape else { unreachable!() };
    shape.lean_id = Some((1 << 32) + u64::from(shape.layout.id));
    Ty::Struct(shape)
}

fn ty(wire: Value) -> Ty {
    serde_json::from_value(wire).unwrap()
}

/// A payload enum with a `u8` tag at offset 0.
fn tagged(id: u32, size: u64, align_log2: u32, variants: &[Ty]) -> Ty {
    let last = variants.len() - 1;
    let discriminants: Vec<String> = (0..=last).map(|i| i.to_string()).collect();
    ty(json!({
        "kind": "adt_enum",
        "layout": {
            "id": id,
            "size": size,
            "align_log2": align_log2,
            "discr": { "width": "isize", "signed": true },
            "discriminants": discriminants,
            "tag_offset": 0,
            "tag": { "width": "i8", "signed": false },
            "tag_valid_start": "0",
            "tag_valid_end": last.to_string(),
            "encoding": { "kind": "direct" },
        },
        "local": false,
        "variants": variants,
    }))
}

fn u8s(bytes: &[u8]) -> Val {
    Val::Array(bytes.iter().copied().map(Val::u8).collect())
}

fn at(alloc_id: u64, offset_bytes: u64) -> PtrVal {
    PtrVal { alloc_id: Some(alloc_id), offset_bytes, width: IntWidth::Isize }
}

fn ptr(alloc_id: u64, offset: u64) -> Val {
    Val::Ptr(at(alloc_id, offset))
}

fn slice_at(alloc_id: u64, offset: u64, len: u64) -> Val {
    Val::SlicePtr { ptr: at(alloc_id, offset), len }
}

fn some(val: Val) -> Val {
    Val::OptionVal(Some(Box::new(val)))
}

fn none() -> Val {
    Val::OptionVal(None)
}

fn pair(a: Val, b: Val) -> Val {
    Val::Tuple(vec![a, b])
}

fn alloc(alloc_id: u64, mutability: Mutability, bytes: &[u8]) -> Allocation {
    let bytes = bytes.iter().map(|&byte| AllocByte::Init { byte, prov: None }).collect();
    Allocation { alloc_id, align_log2: 3, mutability, bytes, live: true }
}

fn mv(local: usize) -> Value {
    json!({ "kind": "move", "local": local })
}

fn cp(local: usize) -> Value {
    json!({ "kind": "copy", "local": local })
}

fn assign(local: usize, value: Value) -> Value {
    json!({ "kind": "assign", "local": local, "value": value })
}

fn block(statements: &[Value], terminator: Value) -> Value {
    json!({ "statements": statements, "terminator": terminator })
}

fn core_call(op: Value, args: &[Value], dst: usize, target: usize) -> Value {
    json!({
        "kind": "core_call",
        "op": op,
        "args": args,
        "dst": { "local": dst, "projection": [] },
        "target": target,
        "unwind": "continue",
    })
}

fn body(arg_count: usize, local_tys: &[Ty], blocks: &[Value]) -> Value {
    json!({
        "arg_count": arg_count,
        "is_unsafe": false,
        "local_tys": local_tys,
        "blocks": blocks,
    })
}

fn program(bodies: &[Value]) -> Value {
    let mut bodies = bodies.to_vec();
    for (i, body) in bodies.iter_mut().enumerate() {
        body["identity"] = json!(format!("rust-path-v1::demo::f{i}"));
    }
    json!({
        "scope": { "kind": "crate" },
        "bodies": bodies,
        "pointer_width_bits": 64,
        "mir_profile_version": 2,
        "has_local_panic_handler": false,
    })
}

/// The program for `target` that consists of `body`.
fn program_for(target: &str, body: Value) -> Value {
    let mut program = program(&[body]);
    program["target"] = json!(target);
    let target: CaptureTarget = serde_json::from_value(json!(target)).unwrap();
    program["pointer_width_bits"] = json!(target.layout().pointer_bits);
    program
}

/// Run `body`, whose locals 1.. are `args`, and return the caller memory too.
fn run(body: Value, args: &[Val], mem: &[Allocation]) -> (Got, Vec<Allocation>) {
    run_program(&program(&[body]), args, mem)
}

/// Run the first body of `program`.
fn run_program(program: &Value, args: &[Val], mem: &[Allocation]) -> (Got, Vec<Allocation>) {
    let program = CaptureInput::from_json_str(&program.to_string()).unwrap().into_program();
    // The memory has the byte order of the program's target.
    let config = EvalConfig::for_program(&program, None).unwrap();
    let caller = CallerMemory { allocations: mem.to_vec() };
    match eval_body_with_caller_mem(&program, 0, args, caller, 1_000, &config).outcome {
        Outcome::Returned(TerminalOut::Returned { ret, caller_mem }) => {
            (Returned(ret), caller_mem.allocations)
        }
        Outcome::Returned(TerminalOut::Unwound { caller_mem }) => (Unwound, caller_mem.allocations),
        Outcome::Aborted { caller_mem } => (Aborted, caller_mem.allocations),
        Outcome::Fault(fault) => match fault.kind {
            FaultKind::Undefined => (Undefined(fault.ub_class), mem.to_vec()),
            FaultKind::Unsupported => (Unsupported, mem.to_vec()),
        },
        other => panic!("unexpected {other:?}"),
    }
}

/// Run one core call that returns a `ret` in the memory `mem`.
#[track_caller]
fn call_in(mem: &[Allocation], op: Value, args: &[(Ty, Val)], ret: &Ty) -> (Got, Vec<Allocation>) {
    call_for(X86_64, mem, &op, args, ret)
}

/// Run one core call in a program for `target`.
#[track_caller]
fn call_for(
    target: &str,
    mem: &[Allocation],
    op: &Value,
    args: &[(Ty, Val)],
    ret: &Ty,
) -> (Got, Vec<Allocation>) {
    let mut local_tys = vec![ret.clone()];
    local_tys.extend(args.iter().map(|(ty, _)| ty.clone()));
    let operands: Vec<Value> = (1..=args.len()).map(mv).collect();
    let call = core_call(op.clone(), &operands, 0, 1);
    let blocks = [block(&[], call), block(&[], json!({ "kind": "ret" }))];
    let vals: Vec<Val> = args.iter().map(|(_, val)| val.clone()).collect();
    run_program(&program_for(target, body(args.len(), &local_tys, &blocks)), &vals, mem)
}

#[track_caller]
fn call(op: Value, args: &[(Ty, Val)], ret: &Ty) -> Got {
    call_in(&[], op, args, ret).0
}

fn width_op(kind: &str, ty: &Ty) -> Value {
    let mut op = serde_json::to_value(ty).unwrap();
    op["kind"] = json!(kind);
    op
}

fn int_op(kind: &str, int_ty: &Ty) -> Value {
    json!({ "kind": kind, "int_ty": int_ty })
}

#[test]
fn integer_byte_conversions_follow_the_named_order() {
    let word = Val::u32(0x0102_0304);
    let (le, be) = (u8s(&[4, 3, 2, 1]), u8s(&[1, 2, 3, 4]));
    let bytes = array(U8, 4);
    // Native order is that of the target.
    for (target, native) in [(X86_64, &le), (BIG_ENDIAN, &be)] {
        for (order, want) in [("le", &le), ("be", &be), ("ne", native)] {
            let op = int_op(&format!("int_to_{order}_bytes"), &U32);
            let got = call_for(target, &[], &op, &[(U32, word.clone())], &bytes).0;
            assert_eq!(got, Returned(want.clone()), "{op} for {target}");
            let op = int_op(&format!("int_from_{order}_bytes"), &U32);
            let got = call_for(target, &[], &op, &[(bytes.clone(), want.clone())], &U32).0;
            assert_eq!(got, Returned(word.clone()), "{op} for {target}");
        }
    }
    let short = [(array(U8, 3), u8s(&[1, 2, 3]))];
    assert_eq!(call(int_op("int_from_le_bytes", &U32), &short, &U32), Unsupported);
}

#[test]
fn rotations_reduce_the_amount_and_swap_reverses_bytes() {
    let x = Val::u8(0b1001_0110);
    for (kind, amount, want) in [
        ("num_rotate_left", 3, 0b1011_0100),
        ("num_rotate_left", 8, 0b1001_0110),
        ("num_rotate_left", 11, 0b1011_0100),
        ("num_rotate_right", 3, 0b1101_0010),
        ("num_rotate_right", 0, 0b1001_0110),
    ] {
        let got = call(width_op(kind, &U8), &[(U8, x.clone()), (U32, Val::u32(amount))], &U8);
        assert_eq!(got, Returned(Val::u8(want)), "{kind} by {amount}");
    }
    let swapped = call(width_op("num_swap_bytes", &U16), &[(U16, Val::u16(0x1234))], &U16);
    assert_eq!(swapped, Returned(Val::u16(0x3412)));
}

#[test]
fn integer_from_covers_only_the_impls_that_core_has() {
    let i8_ty = int(IntWidth::I8, true);
    let i64_ty = int(IntWidth::I64, true);
    let from = |src: &Ty, dst: &Ty, val| {
        call(json!({ "kind": "int_from", "src": src, "dst": dst }), &[(src.clone(), val)], dst)
    };
    assert_eq!(from(&U8, &U64, Val::u8(255)), Returned(Val::u64(255)));
    assert_eq!(from(&U8, &i64_ty, Val::u8(255)), Returned(Val::i64(255)));
    assert_eq!(from(&i8_ty, &i64_ty, Val::i8(-2)), Returned(Val::i64(-2)));
    assert_eq!(from(&U16, &USIZE, Val::u16(7)), Returned(Val::usize_val(7)));
    assert_eq!(from(&i8_ty, &U64, Val::i8(1)), Unsupported);
    assert_eq!(from(&U64, &U32, Val::u64(1)), Unsupported);
    assert_eq!(from(&U32, &USIZE, Val::u32(1)), Unsupported);
}

/// `TryFromIntError`, whose field is `IntErrorKind`.
fn try_from_int_error() -> Ty {
    let kind = json!({
        "kind": "enum",
        "id": 90,
        "discr_width": "isize",
        "discr_signed": true,
        "tag_repr": { "kind": "scalar", "width": "i8", "signed": false },
        "discriminants": ["0", "1", "2", "3", "4", "5"],
    });
    strukt(91, 1, 0, &[(0, ty(kind))])
}

/// `Result<ok, TryFromIntError>` for a one-byte `ok`.
fn try_from_result(ok: &Ty) -> Ty {
    tagged(
        92,
        2,
        0,
        &[strukt(93, 2, 0, &[(1, ok.clone())]), strukt(94, 2, 0, &[(1, try_from_int_error())])],
    )
}

#[test]
fn integer_try_from_reports_the_direction_of_overflow() {
    let i8_ty = int(IntWidth::I8, true);
    let i16_ty = int(IntWidth::I16, true);
    let try_from = |src: &Ty, dst: &Ty, val| {
        let op = json!({ "kind": "int_try_from", "src": src, "dst": dst });
        match call(op, &[(src.clone(), val)], &try_from_result(dst)) {
            Returned(Val::AdtVal { variant: 0, payload }) => match *payload {
                Val::Tuple(fields) => Ok(fields[0].clone()),
                other => panic!("{other:?}"),
            },
            Returned(Val::AdtVal { variant: 1, payload }) => {
                let text = format!("{payload:?}");
                Err(["variant: 2", "variant: 3"].map(|kind| text.contains(kind)))
            }
            other => panic!("{other:?}"),
        }
    };
    let (above, below) = (Err([true, false]), Err([false, true]));
    assert_eq!(try_from(&U16, &U8, Val::u16(255)), Ok(Val::u8(255)));
    assert_eq!(try_from(&U16, &U8, Val::u16(256)), above);
    assert_eq!(try_from(&i16_ty, &U8, Val::i16(-1)), below);
    assert_eq!(try_from(&i16_ty, &i8_ty, Val::i16(-128)), Ok(Val::i8(-128)));
    assert_eq!(try_from(&i16_ty, &i8_ty, Val::i16(-129)), below);
    assert_eq!(try_from(&i16_ty, &i8_ty, Val::i16(128)), above);
    assert_eq!(try_from(&U8, &i8_ty, Val::u8(128)), above);
}

#[test]
fn unwrap_panics_on_the_empty_variants() {
    let unwrap = json!({ "kind": "option_unwrap", "inner": U32 });
    let opt = option(U32);
    assert_eq!(
        call(unwrap.clone(), &[(opt.clone(), some(Val::u32(7)))], &U32),
        Returned(Val::u32(7))
    );
    assert_eq!(call(unwrap.clone(), &[(opt.clone(), none())], &U32), Unwound);
    assert_eq!(call(unwrap, &[(opt, none())], &U8), Unsupported);

    let result = try_from_result(&U8);
    let unwrap = json!({ "kind": "result_unwrap", "ok_ty": U8, "err_ty": try_from_int_error() });
    let convert = |x: u16| {
        let blocks = [
            block(
                &[],
                core_call(json!({ "kind": "int_try_from", "src": U16, "dst": U8 }), &[mv(1)], 2, 1),
            ),
            block(&[], core_call(unwrap.clone(), &[mv(2)], 0, 2)),
            block(&[], json!({ "kind": "ret" })),
        ];
        run(body(1, &[U8, U16, result.clone()], &blocks), &[Val::u16(x)], &[]).0
    };
    assert_eq!(convert(200), Returned(Val::u8(200)));
    assert_eq!(convert(300), Unwound);
}

#[test]
fn size_of_is_the_layout_of_a_sized_type() {
    let size_of = |ty: &Ty| call(json!({ "kind": "mem_size_of", "ty": ty }), &[], &USIZE);
    for (ty, want) in [
        (U64, 8),
        (array(U32, 5), 20),
        (vector_ty(4), 32),
        (reference(SHARED, slice(U8)), 16),
        (try_from_result(&U8), 2),
        (Ty::Vec { elem: Box::new(U8) }, 24),
        (Ty::Box { pointee: Box::new(slice(U8)) }, 16),
    ] {
        assert_eq!(size_of(&ty), Returned(Val::usize_val(want)), "{ty:?}");
    }
    // A tuple has no guaranteed layout.
    assert_eq!(size_of(&tuple(&[U8, U8])), Unsupported);
    assert_eq!(size_of(&slice(U8)), Unsupported);
}

/// `__m256i` for 4 lanes and `__m512i` for 8.
fn vector_ty(lanes: u64) -> Ty {
    let elem = SimdElemTy::Int(IntTy { width: IntWidth::I64, signed: true });
    Ty::Simd { elem, lanes: lanes as usize, align_log2: if lanes == 4 { 5 } else { 6 } }
}

fn lane(bits: u64) -> Val {
    Val::Scalar(ScalarVal::new(IntWidth::I64, true, u128::from(bits)))
}

fn lanes(bits: &[u64]) -> Val {
    Val::Array(bits.iter().copied().map(lane).collect())
}

#[test]
fn mem_zeroed_decodes_every_signed_lane_of_the_accumulator() {
    let zeroed = |ty: &Ty| json!({ "kind": "mem_zeroed", "ty": ty });
    let elem = SimdElemTy::Int(IntTy { width: IntWidth::I64, signed: true });
    for lanes in [4, 8] {
        let v = vector_ty(lanes as u64);
        let op = zeroed(&v);
        for &target in targets::X86_TARGETS.iter().chain([&BIG_ENDIAN]) {
            let got = call_for(target, &[], &op, &[], &v).0;
            assert_eq!(got, Returned(Val::Array(vec![Val::i64(0); lanes])), "{target}");
        }
        assert_eq!(call(op.clone(), &[(U64, Val::u64(0))], &v), Unsupported);
        let other = Ty::Simd { elem, lanes, align_log2: 3 };
        assert_eq!(call(op, &[], &other), Unsupported);
    }
    // Three lanes would need tail padding to meet the alignment.
    let padded = Ty::Simd { elem, lanes: 3, align_log2: 4 };
    assert_eq!(call(zeroed(&padded), &[], &padded), Unsupported);
}

/// Lanes that differ in all of their dwords.
const X: [u64; 8] = [
    0x0000_0001_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0x8000_0000_8000_0000,
    0x0123_4567_89ab_cdef,
    0,
    1,
    0xfedc_ba98_7654_3210,
    0x7fff_ffff_0000_0002,
];
const Y: [u64; 8] = [
    3,
    0xffff_ffff_ffff_ffff,
    0x8000_0000_0000_0002,
    0x1111_1111_2222_2222,
    9,
    u64::MAX,
    0x0000_0010_0000_0020,
    5,
];

#[test]
fn vector_operations_work_lane_by_lane() {
    type Lanewise = (&'static str, fn(u64, u64) -> u64);
    let ops: [Lanewise; 7] = [
        ("simd_add", u64::wrapping_add),
        ("simd_sub", u64::wrapping_sub),
        ("simd_mul", u64::wrapping_mul),
        ("simd_and", |x, y| x & y),
        ("simd_or", |x, y| x | y),
        ("simd_xor", |x, y| x ^ y),
        ("x86_mul_epu32", |x, y| (x & 0xffff_ffff) * (y & 0xffff_ffff)),
    ];
    for n in [4, 8] {
        let v = vector_ty(n as u64);
        let args = [(v.clone(), lanes(&X[..n])), (v.clone(), lanes(&Y[..n]))];
        for (kind, f) in ops {
            let want: Vec<u64> = X.iter().zip(Y).take(n).map(|(&x, y)| f(x, y)).collect();
            let got = call(json!({ "kind": kind, "ty": v }), &args, &v);
            assert_eq!(got, Returned(lanes(&want)), "{kind} on {n} lanes");
        }
        for (kind, imm, f) in [
            ("x86_srli_epi64", 47, (|x| x >> 47) as fn(u64) -> u64),
            ("x86_slli_epi64", 32, |x| x << 32),
            ("x86_srli_epi64", 64, |_| 0),
            ("x86_slli_epi64", 255, |_| 0),
        ] {
            let want: Vec<u64> = X.iter().take(n).map(|&x| f(x)).collect();
            let op = json!({ "kind": kind, "ty": v, "imm": imm });
            assert_eq!(call(op, &args[..1], &v), Returned(lanes(&want)), "{kind} {imm}");
        }
        for (kind, imm) in [("x86_srli_epi64", 256), ("x86_shuffle_epi32", 256)] {
            let op = json!({ "kind": kind, "ty": v, "imm": imm });
            assert_eq!(call(op, &args[..1], &v), Unsupported, "{kind} {imm}");
        }
        // A comparison sets every bit of a lane where it holds. The lanes are
        // signed, so `u64::MAX` is below 1.
        type Comparison = (&'static str, fn(i64, i64) -> bool);
        let comparisons: [Comparison; 6] = [
            ("simd_eq", |x, y| x == y),
            ("simd_ne", |x, y| x != y),
            ("simd_lt", |x, y| x < y),
            ("simd_le", |x, y| x <= y),
            ("simd_gt", |x, y| x > y),
            ("simd_ge", |x, y| x >= y),
        ];
        for (kind, holds) in comparisons {
            let mask = |(&x, y): (&u64, u64)| {
                if holds(x.cast_signed(), y.cast_signed()) { u64::MAX } else { 0 }
            };
            let want: Vec<u64> = X.iter().zip(Y).take(n).map(mask).collect();
            let got = call(json!({ "kind": kind, "ty": v }), &args, &v);
            assert_eq!(got, Returned(lanes(&want)), "{kind} on {n} lanes");
        }
    }
}

/// `shuffle_epi32` picks four dwords in each 128-bit block, and `set_epi64x`
/// takes the highest lane first.
#[test]
fn vector_construction_and_shuffles_order_lanes() {
    let v = vector_ty(4);
    let input = [
        0x0000_0001_0000_0000,
        0x0000_0003_0000_0002,
        0x0000_0011_0000_0010,
        0x0000_0013_0000_0012,
    ];
    for (imm, want) in [
        (0b11_10_01_00, input),
        (0b00_11_00_01, [0x1, 0x3, 0x0000_0010_0000_0011, 0x0000_0010_0000_0013]),
        (0b01_00_11_10, [input[1], input[0], input[3], input[2]]),
    ] {
        let op = json!({ "kind": "x86_shuffle_epi32", "ty": v, "imm": imm });
        assert_eq!(call(op, &[(v.clone(), lanes(&input))], &v), Returned(lanes(&want)), "{imm:#b}");
    }

    let i64_ty = int(IntWidth::I64, true);
    let i32_ty = int(IntWidth::I32, true);
    for n in [4, 8] {
        let v = vector_ty(n);
        let args: Vec<(Ty, Val)> = (1..=n).map(|i| (i64_ty.clone(), lane(i))).collect();
        let set = json!({ "kind": "x86_set_epi64", "ty": v });
        let want: Vec<u64> = (1..=n).rev().collect();
        assert_eq!(call(set.clone(), &args, &v), Returned(lanes(&want)));
        assert_eq!(call(set, &args[1..], &v), Unsupported, "a missing lane");

        let set1 = json!({ "kind": "x86_set1_epi32", "ty": v });
        let got = call(set1, &[(i32_ty.clone(), Val::i32(-2))], &v);
        assert_eq!(got, Returned(lanes(&vec![0xffff_fffe_ffff_fffe; n as usize])));
    }
}

#[test]
fn unaligned_reads_separate_undefined_from_unsupported() {
    let read = |ptr_val: Val, target: Allocation| {
        let op = json!({ "kind": "ptr_read_unaligned", "mutability": "shared", "ty": U32 });
        call_in(&[target], op, &[(raw(SHARED, U32), ptr_val)], &U32).0
    };
    let bytes = alloc(1, SHARED, &[1, 2, 3, 4, 5, 6]);
    let mut freed = bytes.clone();
    freed.live = false;
    let mut hole = bytes.clone();
    hole.bytes[4] = AllocByte::Uninit;
    let mut marked = bytes.clone();
    marked.bytes[4] = AllocByte::Init { byte: 5, prov: Some(1) };
    let null = PtrVal { alloc_id: None, offset_bytes: 0, width: IntWidth::Isize };

    assert_eq!(read(ptr(1, 1), bytes.clone()), Returned(Val::u32(0x0504_0302)));
    assert_eq!(
        read(Val::Ptr(null), bytes.clone()),
        Undefined(Some(UbClass::NullOrNoProvPtrAccess))
    );
    assert_eq!(read(ptr(1, 3), bytes), Undefined(Some(UbClass::OutOfBoundsMemoryAccess)));
    assert_eq!(read(ptr(1, 1), freed), Undefined(Some(UbClass::DanglingOrUnknownAllocAccess)));
    assert_eq!(read(ptr(1, 1), hole), Undefined(Some(UbClass::UninitMemoryRead)));
    assert_eq!(read(ptr(1, 1), marked), Unsupported);
}

/// Marked bytes stay unsupported for a vector read, too, when the body is not
/// one of the closed array loads.
#[test]
fn marked_vector_reads_need_the_closed_array_load() {
    let v = vector_ty(4);
    let op = json!({ "kind": "ptr_read_unaligned", "mutability": "shared", "ty": v });
    let mut bytes = alloc(1, SHARED, &[1; 32]);
    let args = [(raw(SHARED, v.clone()), ptr(1, 0))];
    let want = lanes(&[0x0101_0101_0101_0101; 4]);
    assert_eq!(call_in(&[bytes.clone()], op.clone(), &args, &v).0, Returned(want));
    bytes.bytes[31] = AllocByte::Init { byte: 1, prov: Some(1) };
    assert_eq!(call_in(&[bytes], op, &args, &v).0, Unsupported);
}

#[test]
fn unaligned_writes_check_the_target() {
    let write = |target: Allocation, offset| {
        let op = json!({ "kind": "ptr_write_unaligned", "ty": U32 });
        let args = [(raw(MUT, U32), ptr(1, offset)), (U32, Val::u32(0x0a0b_0c0d))];
        call_in(&[target], op, &args, &Ty::Unit)
    };
    let target = alloc(1, MUT, &[0; 6]);
    let after = alloc(1, MUT, &[0, 0x0d, 0x0c, 0x0b, 0x0a, 0]);
    assert_eq!(write(target.clone(), 1), (Returned(Val::Unit), vec![after]));
    assert_eq!(write(target, 3).0, Undefined(Some(UbClass::OutOfBoundsMemoryAccess)));
    assert_eq!(
        write(alloc(1, SHARED, &[0; 6]), 1).0,
        Undefined(Some(UbClass::WriteToReadOnlyMemory))
    );
}

#[test]
fn pointer_casts_keep_address_and_mutability() {
    let op = json!({ "kind": "ptr_cast", "mutability": "shared" });
    let mem = [alloc(1, SHARED, &[0; 6])];
    let thin = [(raw(SHARED, U32), ptr(1, 5))];
    assert_eq!(call_in(&mem, op.clone(), &thin, &raw(SHARED, U8)).0, Returned(ptr(1, 5)));
    let wide = [(raw(SHARED, slice(U8)), slice_at(1, 2, 4))];
    assert_eq!(call_in(&mem, op.clone(), &wide, &raw(SHARED, U64)).0, Returned(ptr(1, 2)));
    assert_eq!(call_in(&mem, op, &thin, &raw(MUT, U8)).0, Unsupported);
}

#[test]
fn subslices_panic_on_bad_bounds() {
    let mem = [alloc(1, SHARED, &[1, 2, 3, 4, 5])];
    let bytes = reference(SHARED, slice(U8));
    let index = |kind: &str, idx: (Ty, Val)| {
        let op = json!({ "kind": kind, "mutability": "shared", "elem": U8 });
        call_in(&mem, op, &[(bytes.clone(), slice_at(1, 0, 5)), idx], &bytes).0
    };
    let between = |start, end| index("slice_index_range", (range(USIZE), Val::range(start, end)));
    let from = |start| {
        let ty = Ty::RangeFrom { elem: Box::new(USIZE) };
        index("slice_index_range_from", (ty, Val::range_from(start)))
    };
    let to = |end| {
        let ty = Ty::RangeTo { elem: Box::new(USIZE) };
        index("slice_index_range_to", (ty, Val::range_to(end)))
    };
    assert_eq!(between(1, 4), Returned(slice_at(1, 1, 3)));
    assert_eq!(between(5, 5), Returned(slice_at(1, 5, 0)));
    assert_eq!(between(4, 6), Unwound);
    assert_eq!(between(3, 2), Unwound);
    assert_eq!(from(5), Returned(slice_at(1, 5, 0)));
    assert_eq!(from(6), Unwound);
    assert_eq!(to(5), Returned(slice_at(1, 0, 5)));
    assert_eq!(to(6), Unwound);

    // A mutable subslice needs a mutable slice.
    let op = json!({ "kind": "slice_index_range_from", "mutability": "mut", "elem": U8 });
    let args =
        [(bytes, slice_at(1, 0, 5)), (Ty::RangeFrom { elem: Box::new(USIZE) }, Val::range_from(0))];
    let got = call_in(&mem, op, &args, &reference(MUT, slice(U8))).0;
    assert!(matches!(got, Undefined(_)), "{got:?}");
}

#[test]
fn slice_queries_and_splits() {
    let mem = [alloc(1, SHARED, &[1, 2, 3, 4, 5])];
    let bytes = reference(SHARED, slice(U8));
    let of = |op: Value, len, ret: &Ty| {
        call_in(&mem, op, &[(bytes.clone(), slice_at(1, 0, len))], ret).0
    };
    let is_empty = json!({ "kind": "slice_is_empty", "elem": U8 });
    assert_eq!(of(is_empty.clone(), 0, &Ty::Bool), Returned(Val::Bool(true)));
    assert_eq!(of(is_empty, 5, &Ty::Bool), Returned(Val::Bool(false)));

    let last = json!({ "kind": "slice_last", "elem": U8 });
    let byte = option(reference(SHARED, U8));
    assert_eq!(of(last.clone(), 5, &byte), Returned(some(ptr(1, 4))));
    assert_eq!(of(last, 0, &byte), Returned(none()));

    let sub = |len, start, end| {
        let args = [(bytes.clone(), slice_at(1, 0, len)), (range(USIZE), Val::range(start, end))];
        let op = json!({ "kind": "slice_get_range", "elem": U8 });
        call_in(&mem, op, &args, &option(bytes.clone())).0
    };
    assert_eq!(sub(5, 2, 5), Returned(some(slice_at(1, 2, 3))));
    assert_eq!(sub(5, 5, 5), Returned(some(slice_at(1, 5, 0))));
    assert_eq!(sub(5, 4, 3), Returned(none()));
    assert_eq!(sub(5, 0, 6), Returned(none()));
    assert!(matches!(sub(6, 0, 7), Undefined(_)));

    let chunk = |n| option(reference(SHARED, array(U8, n)));
    let first = |n: u64| json!({ "kind": "slice_first_chunk", "elem": U8, "len": n });
    let last = |n: u64| json!({ "kind": "slice_last_chunk", "elem": U8, "len": n });
    assert_eq!(of(first(4), 5, &chunk(4)), Returned(some(ptr(1, 0))));
    assert_eq!(of(last(4), 5, &chunk(4)), Returned(some(ptr(1, 1))));
    assert_eq!(of(first(4), 3, &chunk(4)), Returned(none()));
    assert_eq!(of(last(4), 3, &chunk(4)), Returned(none()));

    let chunks = |n: u64| {
        let ret = tuple(&[reference(SHARED, slice(array(U8, n))), bytes.clone()]);
        of(json!({ "kind": "slice_as_chunks", "elem": U8, "len": n }), 5, &ret)
    };
    assert_eq!(chunks(2), Returned(pair(slice_at(1, 0, 2), slice_at(1, 4, 1))));
    assert_eq!(chunks(0), Unwound);

    // `as_chunks` also splits a slice of arrays. `first_chunk` does not.
    let mem = [alloc(1, SHARED, &[0; 10])];
    let on_arrays = |kind: &str, elem: Ty, len, ret: &Ty| {
        let args = [(reference(SHARED, slice(elem.clone())), slice_at(1, 0, len))];
        call_in(&mem, json!({ "kind": kind, "elem": elem, "len": 2 }), &args, ret).0
    };
    let split = |elem: Ty, len| {
        let chunk = reference(SHARED, slice(array(elem.clone(), 2)));
        let ret = tuple(&[chunk, reference(SHARED, slice(elem.clone()))]);
        on_arrays("slice_as_chunks", elem, len, &ret)
    };
    let two = array(U8, 2);
    assert_eq!(split(two.clone(), 5), Returned(pair(slice_at(1, 0, 2), slice_at(1, 8, 1))));
    assert_eq!(split(array(U8, 0), 5), Unsupported);
    let cell = Ty::UnsafeCell { inner: Box::new(U8) };
    let atomic = Ty::Atomic { inner: Box::new(U8) };
    for elem in [cell, atomic] {
        assert_eq!(split(array(elem, 2), 5), Unsupported);
    }
    let chunk = option(reference(SHARED, array(two.clone(), 2)));
    assert_eq!(on_arrays("slice_first_chunk", two, 5, &chunk), Unsupported);
    let mem = [alloc(1, SHARED, &[1, 2, 3, 4, 5])];

    let split = |mid| {
        let op = json!({ "kind": "slice_split_at", "mutability": "shared", "elem": U8 });
        let args = [(bytes.clone(), slice_at(1, 0, 5)), (USIZE, Val::usize_val(mid))];
        call_in(&mem, op, &args, &tuple(&[bytes.clone(), bytes.clone()])).0
    };
    assert_eq!(split(5), Returned(pair(slice_at(1, 0, 5), slice_at(1, 5, 0))));
    assert_eq!(split(6), Unwound);
}

#[test]
fn arrays_from_slices_need_the_exact_length() {
    let mem = [alloc(1, SHARED, &[1, 2, 3])];
    let error = strukt(95, 0, 0, &[(0, Ty::Unit)]);
    let result = tagged(
        96,
        3,
        0,
        &[strukt(97, 3, 0, &[(1, array(U8, 2))]), strukt(98, 3, 0, &[(1, error)])],
    );
    let convert = |len| {
        let op = json!({ "kind": "array_try_from_slice", "elem": U8, "len": 2 });
        call_in(&mem, op, &[(reference(SHARED, slice(U8)), slice_at(1, 0, len))], &result).0
    };
    let ok = Val::AdtVal { variant: 0, payload: Box::new(Val::Tuple(vec![u8s(&[1, 2])])) };
    assert_eq!(convert(2), Returned(ok));
    assert!(matches!(convert(3), Returned(Val::AdtVal { variant: 1, .. })));
}

#[test]
fn copy_from_slice_panics_on_unequal_lengths() {
    let mem = [alloc(1, MUT, &[0; 4]), alloc(2, SHARED, &[1, 2, 3, 4])];
    let copy = |dst_len, src_len| {
        let args = [
            (reference(MUT, slice(U8)), slice_at(1, 0, dst_len)),
            (reference(SHARED, slice(U8)), slice_at(2, 0, src_len)),
        ];
        call_in(&mem, json!({ "kind": "slice_copy_from_slice", "elem": U8 }), &args, &Ty::Unit)
    };
    let copied = vec![alloc(1, MUT, &[1, 2, 3, 0]), mem[1].clone()];
    assert_eq!(copy(3, 3), (Returned(Val::Unit), copied));
    assert_eq!(copy(4, 3), (Unwound, mem.to_vec()));
}

/// Items of an iterator, taken by calling `next` through `&mut` until `None`.
///
/// `make` lists the core calls that build the iterator: the operation, the
/// locals it takes, and the type of its result, which is the next free local.
/// The first locals are the arguments.
fn items(
    next: &str,
    item: &Ty,
    args: &[(Ty, Val)],
    make: &[(&str, &[usize], Ty)],
    mem: &[Allocation],
) -> Vec<Val> {
    items_for(X86_64, next, item, args, make, mem)
}

/// [`items`] in a program for `target`.
fn items_for(
    target: &str,
    next: &str,
    item: &Ty,
    args: &[(Ty, Val)],
    make: &[(&str, &[usize], Ty)],
    mem: &[Allocation],
) -> Vec<Val> {
    let mut tys = vec![option(item.clone())];
    tys.extend(args.iter().map(|(ty, _)| ty.clone()));
    let mut blocks = Vec::new();
    for (kind, from, ret) in make {
        let operands: Vec<Value> = from.iter().copied().map(mv).collect();
        let call = core_call(json!({ "kind": kind }), &operands, tys.len(), blocks.len() + 1);
        blocks.push(block(&[], call));
        tys.push(ret.clone());
    }
    let iter = tys.len() - 1;
    let receiver = tys.len();
    tys.push(reference(MUT, tys[iter].clone()));
    let borrow = assign(
        receiver,
        json!({ "kind": "ref", "mutability": "mut", "place": { "local": iter, "projection": [] } }),
    );
    let vals: Vec<Val> = args.iter().map(|(_, val)| val.clone()).collect();
    let mut out = Vec::new();
    // Run once for each prefix, which keeps every item an observable result.
    loop {
        let mut blocks = blocks.clone();
        for _ in 0..=out.len() {
            let call = core_call(json!({ "kind": next }), &[mv(receiver)], 0, blocks.len() + 1);
            blocks.push(block(std::slice::from_ref(&borrow), call));
        }
        blocks.push(block(&[], json!({ "kind": "ret" })));
        match run_program(&program_for(target, body(args.len(), &tys, &blocks)), &vals, mem).0 {
            Returned(Val::OptionVal(Some(val))) => out.push(*val),
            Returned(Val::OptionVal(None)) => return out,
            other => panic!("{make:?}: {other:?} after {out:?}"),
        }
    }
}

fn usizes(vals: &[u64]) -> Vec<Val> {
    vals.iter().copied().map(Val::usize_val).collect()
}

#[test]
fn range_iterators_yield_each_index_once() {
    let half_open = range(USIZE);
    let inclusive = strukt(80, 24, 3, &[(0, USIZE), (8, USIZE), (16, Ty::Bool)]);
    let rev = strukt(81, 24, 3, &[(0, inclusive.clone())]);
    let rev_half_open = strukt(82, 16, 3, &[(0, half_open.clone())]);

    let forward = |start, end| {
        let args = [(half_open.clone(), Val::range(start, end))];
        items("range_next", &USIZE, &args, &[("range_into_iter", &[1], half_open.clone())], &[])
    };
    assert_eq!(forward(3, 6), usizes(&[3, 4, 5]));
    assert_eq!(forward(6, 6), []);
    assert_eq!(forward(6, 3), []);
    assert_eq!(forward(u64::MAX - 1, u64::MAX), usizes(&[u64::MAX - 1]));

    let backward = |start, end| {
        let args = [(half_open.clone(), Val::range(start, end))];
        items("range_next", &USIZE, &args, &[("range_rev", &[1], rev_half_open.clone())], &[])
    };
    assert_eq!(backward(3, 6), usizes(&[5, 4, 3]));
    assert_eq!(backward(3, 3), []);

    let closed = |lo, hi, reverse: bool| {
        let args = [(USIZE, Val::usize_val(lo)), (USIZE, Val::usize_val(hi))];
        let make = [
            ("range_inclusive_new", &[1, 2][..], inclusive.clone()),
            ("range_rev", &[3], rev.clone()),
        ];
        items("range_next", &USIZE, &args, &make[..1 + usize::from(reverse)], &[])
    };
    assert_eq!(closed(3, 5, false), usizes(&[3, 4, 5]));
    assert_eq!(closed(3, 5, true), usizes(&[5, 4, 3]));
    assert_eq!(closed(0, 0, true), usizes(&[0]));
    assert_eq!(closed(1, 0, true), []);
    assert_eq!(closed(u64::MAX, u64::MAX, false), usizes(&[u64::MAX]));
}

/// Every other index type keeps its range in a struct, and a signed one is
/// ordered by value, not by bits.
#[test]
fn typed_range_iterators_follow_the_index_order() {
    let (byte, word) = (int(IntWidth::I8, true), int(IntWidth::Isize, true));
    let u16s = |v: &[u16]| v.iter().copied().map(Val::u16).collect::<Vec<_>>();
    let i8s = |v: &[i8]| v.iter().copied().map(Val::i8).collect::<Vec<_>>();
    let isizes = |v: &[i64]| v.iter().copied().map(Val::isize_val).collect::<Vec<_>>();
    targets::on_each_target(|on| {
        let target = TargetLayout::current();
        let run = |index: &Ty, size: u64, align, at: fn(i64) -> Val, lo, hi, closed, reverse| {
            // The flag precedes the bounds here: `next` follows the offsets.
            let (len, fields) = if closed {
                let bounds = [(size, index.clone()), (2 * size, index.clone())];
                (3 * size, [&bounds[..], &[(0, Ty::Bool)]].concat())
            } else {
                (2 * size, vec![(size, index.clone()), (0, index.clone())])
            };
            let state = strukt(83, len, align, &fields);
            let rev = strukt(85, len, align, &[(0, state.clone())]);
            let items = |args: &[(Ty, Val)], make: &[(&str, &[usize], Ty)]| {
                items_for(on.name, "range_next", index, args, make, &[])
            };
            if closed {
                let args = [(index.clone(), at(lo)), (index.clone(), at(hi))];
                let make = [("range_inclusive_new", &[1, 2][..], state), ("range_rev", &[3], rev)];
                items(&args, &make[..1 + usize::from(reverse)])
            } else {
                let args = [(state.clone(), Val::Tuple(vec![at(lo), at(hi)]))];
                let first = if reverse { ("range_rev", rev) } else { ("range_into_iter", state) };
                items(&args, &[(first.0, &[1], first.1)])
            }
        };
        let u16_at = |v| Val::u16(v as u16);
        let align = target.i16_align_log2;
        assert_eq!(run(&U16, 2, align, u16_at, 3, 6, false, false), u16s(&[3, 4, 5]));
        assert_eq!(run(&U16, 2, align, u16_at, 3, 6, false, true), u16s(&[5, 4, 3]));
        assert_eq!(run(&U16, 2, align, u16_at, 65534, 65535, true, false), u16s(&[65534, 65535]));
        assert_eq!(run(&U16, 2, align, u16_at, 6, 3, true, false), []);
        let i8_at = |v| Val::i8(v as i8);
        assert_eq!(run(&byte, 1, 0, i8_at, -2, 2, false, false), i8s(&[-2, -1, 0, 1]));
        assert_eq!(run(&byte, 1, 0, i8_at, -1, 1, true, true), i8s(&[1, 0, -1]));
        assert_eq!(run(&byte, 1, 0, i8_at, 1, -1, false, false), []);
        assert_eq!(run(&byte, 1, 0, i8_at, 126, 127, true, false), i8s(&[126, 127]));
        assert_eq!(run(&byte, 1, 0, i8_at, -128, -128, true, true), i8s(&[-128]));
        // The least and the greatest value have the width of the target.
        let (size, align) = (target.words(1).size, target.pointer_align_log2);
        let max = (target.usize_max() >> 1) as i64;
        let run = |lo, hi, closed| run(&word, size, align, Val::isize_val, lo, hi, closed, false);
        assert_eq!(run(-1, 2, false), isizes(&[-1, 0, 1]));
        assert_eq!(run(max - 1, max, true), isizes(&[max - 1, max]));
        assert_eq!(run(-max - 1, -max, true), isizes(&[-max - 1, -max]));
        assert_eq!(run(max, -max - 1, true), []);
    });
}

#[test]
fn slice_iterators_yield_references_in_order() {
    let mem = [alloc(1, SHARED, &[1, 2, 3, 4, 5]), alloc(2, SHARED, &[0; 24])];
    let bytes = reference(SHARED, slice(U8));
    let words = reference(SHARED, slice(U64));
    let byte = reference(SHARED, U8);
    let word = reference(SHARED, U64);
    let iter = iterator(strukt(70, 16, 3, &[(0, bytes.clone())]));
    let args = [(bytes.clone(), slice_at(1, 0, 5)), (words.clone(), slice_at(2, 0, 3))];

    let plain = [("slice_iter", &[1][..], iter.clone())];
    let got = items("slice_next", &byte, &args[..1], &plain, &mem);
    assert_eq!(got, (0..5).map(|i| ptr(1, i)).collect::<Vec<_>>());
    assert_eq!(items("slice_next", &byte, &[(bytes.clone(), slice_at(1, 5, 0))], &plain, &mem), []);

    // `zip` stops with the shorter side.
    let zipped = iterator(strukt(71, 32, 3, &[(0, bytes.clone()), (16, words)]));
    let make = [plain[0].clone(), ("slice_zip", &[3, 2], zipped)];
    let got = items("slice_next", &tuple(&[byte.clone(), word]), &args, &make, &mem);
    assert_eq!(got, (0..3).map(|i| pair(ptr(1, i), ptr(2, 8 * i))).collect::<Vec<_>>());

    let counted = iterator(strukt(72, 24, 3, &[(0, bytes.clone()), (16, USIZE)]));
    let make = [plain[0].clone(), ("slice_enumerate", &[2], counted)];
    let got = items("slice_next", &tuple(&[USIZE, byte]), &args[..1], &make, &mem);
    assert_eq!(got, (0..5).map(|i| pair(Val::usize_val(i), ptr(1, i))).collect::<Vec<_>>());

    // `chunks_exact` drops the remainder, and refuses a width of zero.
    let chunks = iterator(strukt(73, 24, 3, &[(0, bytes.clone()), (16, USIZE), (24, Ty::Unit)]));
    let args = |width| [args[0].clone(), (USIZE, Val::usize_val(width))];
    let make = [("slice_chunks_exact", &[1, 2][..], chunks.clone())];
    let got = items("slice_next", &bytes, &args(2), &make, &mem);
    assert_eq!(got, [slice_at(1, 0, 2), slice_at(1, 2, 2)]);

    // `enumerate` counts the chunks, not their elements.
    let counted = iterator(strukt(75, 32, 3, &[(0, bytes.clone()), (16, USIZE), (24, USIZE)]));
    let make = [make[0].clone(), ("slice_enumerate", &[3], counted)];
    let item = tuple(&[USIZE, bytes.clone()]);
    let got = items("slice_next", &item, &args(2), &make, &mem);
    let numbered = |i| pair(Val::usize_val(i), slice_at(1, 2 * i, 2));
    assert_eq!(got, [numbered(0), numbered(1)]);
    assert_eq!(items("slice_next", &item, &args(6), &make, &mem), []);
    let call = core_call(json!({ "kind": "slice_chunks_exact" }), &[mv(1), mv(2)], 3, 1);
    let blocks = [block(&[], call), block(&[], json!({ "kind": "ret" }))];
    let make_only = body(2, &[Ty::Unit, bytes.clone(), USIZE, chunks], &blocks);
    let [(_, all), _] = args(0);
    assert_eq!(run(make_only, &[all, Val::usize_val(0)], &mem).0, Unwound);
}

/// A slice of pairs of `usize`, split with `as_chunks::<2>()` and read in a
/// loop over `chunks_exact(2).enumerate()`. The machine gives the pairs their
/// size, and the cursor of the loop lies in its memory between two steps.
#[test]
fn chunks_of_arrays_follow_the_machine() {
    for (target, word) in [(X86_64, 8u64), (BIG_ENDIAN, 8), (ARMV7, 4), (MSP430, 2)] {
        let array_ty = array(USIZE, 2);
        let pairs = reference(SHARED, slice(array_ty.clone()));
        let mem = [alloc(1, SHARED, &vec![0; 5 * 2 * word as usize])];
        // `len` pairs, starting with pair `i`.
        let at = |i, len| slice_at(1, i * 2 * word, len);

        let op = json!({ "kind": "slice_as_chunks", "elem": array_ty, "len": 2 });
        let chunks = reference(SHARED, slice(array(array_ty, 2)));
        let args = [(pairs.clone(), at(0, 5))];
        let got = call_for(target, &mem, &op, &args, &tuple(&[chunks, pairs.clone()])).0;
        assert_eq!(got, Returned(pair(at(0, 2), at(4, 1))), "{target}");

        let cursor = |id, words, last| {
            let fields = [(0, pairs.clone()), (2 * word, USIZE), (3 * word, last)];
            iterator(strukt(id, words * word, word.ilog2(), &fields))
        };
        let make = [
            ("slice_chunks_exact", &[1, 2][..], cursor(76, 5, Ty::Unit)),
            ("slice_enumerate", &[3], cursor(77, 6, USIZE)),
        ];
        let args = [args[0].clone(), (USIZE, Val::usize_val(2))];
        let item = tuple(&[USIZE, pairs.clone()]);
        let got = items_for(target, "slice_next", &item, &args, &make, &mem);
        let numbered = |i| pair(Val::usize_val(i), at(2 * i, 2));
        assert_eq!(got, [numbered(0), numbered(1)], "{target}");
    }
}

/// Mutable items reach the caller's memory.
#[test]
fn windows_overlap_and_discard_the_short_tail() {
    let mem = [alloc(1, SHARED, &[0; 32])];
    let words = reference(SHARED, slice(USIZE));
    let size = Ty::NonZero(IntTy { width: IntWidth::Isize, signed: false });
    let iter = iterator(strukt(74, 24, 3, &[(0, words.clone()), (16, size)]));
    let make = [("slice_windows", &[1, 2][..], iter)];
    let args = |width| [(words.clone(), slice_at(1, 0, 4)), (USIZE, Val::usize_val(width))];
    let got = items("slice_next", &words, &args(3), &make, &mem);
    assert_eq!(got, [slice_at(1, 0, 3), slice_at(1, 8, 3)]);
    assert!(items("slice_next", &words, &args(5), &make, &mem).is_empty());
}

#[test]
fn mutable_slice_iterator_items_are_writable() {
    let items = reference(MUT, slice(U8));
    let iter = iterator(strukt(74, 16, 3, &[(0, items.clone())]));
    let item = reference(MUT, U8);
    let tys = [Ty::Unit, items, iter.clone(), reference(MUT, iter), option(item.clone()), item];
    let borrow = assign(
        3,
        json!({ "kind": "ref", "mutability": "mut", "place": { "local": 2, "projection": [] } }),
    );
    let store = json!({
        "kind": "assign_place",
        "place": { "local": 5, "projection": [{ "kind": "deref" }] },
        "value": { "kind": "use", "operand": constant(&U8, 9) },
    });
    let blocks = [
        block(&[], core_call(json!({ "kind": "slice_iter" }), &[mv(1)], 2, 1)),
        block(&[borrow], core_call(json!({ "kind": "slice_next" }), &[mv(3)], 4, 2)),
        block(&[], core_call(json!({ "kind": "option_unwrap", "inner": tys[5] }), &[mv(4)], 5, 3)),
        block(&[store], json!({ "kind": "ret" })),
    ];
    let got = run(body(1, &tys, &blocks), &[slice_at(1, 0, 2)], &[alloc(1, MUT, &[1, 2])]);
    assert_eq!(got, (Returned(Val::Unit), vec![alloc(1, MUT, &[9, 2])]));
}

fn constant(ty: &Ty, bits: u64) -> Value {
    json!({
        "kind": "constant",
        "ty": ty,
        "lit": { "kind": "scalar", "bits": bits.to_string() },
    })
}

fn field(index: usize, ty: &Ty) -> Value {
    json!({ "kind": "field", "index": index, "ty": ty })
}

fn copy_place(local: usize, projection: &[Value]) -> Value {
    json!({ "kind": "copy_place", "place": { "local": local, "projection": projection } })
}

fn usage(operand: Value) -> Value {
    json!({ "kind": "use", "operand": operand })
}

/// Field order in a struct value is that of the declaration, whatever the
/// layout does.
#[test]
fn struct_fields_are_built_assigned_and_read() {
    let record = strukt(60, 16, 3, &[(8, U8), (0, U64)]);
    let build = json!({ "kind": "aggregate_struct", "ty": record, "fields": [cp(1), cp(2)] });
    let bump = json!({
        "kind": "assign_place",
        "place": { "local": 0, "projection": [field(1, &U64)] },
        "value": usage(constant(&U64, 77)),
    });
    let ret = json!({ "kind": "ret" });
    let tys = [record.clone(), U8, U64];
    let args = [Val::u8(5), Val::u64(6)];
    let got = run(body(2, &tys, &[block(&[assign(0, build), bump], ret.clone())]), &args, &[]);
    assert_eq!(got.0, Returned(pair(Val::u8(5), Val::u64(77))));

    // The same field through a reference: the bytes at offset 0.
    let read = assign(0, usage(copy_place(1, &[json!({ "kind": "deref" }), field(1, &U64)])));
    let tys = [U64, reference(SHARED, record)];
    let mut bytes = alloc(1, SHARED, &[0; 16]);
    bytes.bytes[0] = AllocByte::Init { byte: 42, prov: None };
    bytes.bytes[9..].fill(AllocByte::Uninit);
    let got = run(body(1, &tys, &[block(&[read], ret)]), &[ptr(1, 0)], &[bytes]);
    assert_eq!(got.0, Returned(Val::u64(42)), "padding may be uninitialized");
}

/// `enum { A(u8), B }` built, inspected, and read through each variant.
#[test]
fn payload_enums_read_only_the_active_variant() {
    let shape = tagged(61, 2, 0, &[strukt(62, 2, 0, &[(1, U8)]), strukt(63, 2, 0, &[])]);
    let isize_ty = int(IntWidth::Isize, true);
    let ret = json!({ "kind": "ret" });
    let build = |variant: usize, fields: Value| {
        let value = json!({
            "kind": "aggregate_adt_enum", "ty": shape, "variant_idx": variant, "fields": fields,
        });
        assign(1, value)
    };
    let (a, b) = (build(0, json!([constant(&U8, 9)])), build(1, json!([])));
    for (stmt, want) in [(&a, 0), (&b, 1)] {
        let discriminant =
            json!({ "kind": "discriminant", "place": { "local": 1, "projection": [] } });
        let blocks = [block(&[stmt.clone(), assign(0, discriminant)], ret.clone())];
        let got = run(body(0, &[isize_ty.clone(), shape.clone()], &blocks), &[], &[]);
        assert_eq!(got.0, Returned(Val::isize_val(want)));
    }
    let payload = |stmt: &Value| {
        let read = copy_place(1, &[json!({ "kind": "downcast", "variant_idx": 0 }), field(0, &U8)]);
        let blocks = [block(&[stmt.clone(), assign(0, usage(read))], ret.clone())];
        run(body(0, &[U8, shape.clone()], &blocks), &[], &[]).0
    };
    assert_eq!(payload(&a), Returned(Val::u8(9)));
    let got = payload(&b);
    assert!(matches!(got, Undefined(_)), "{got:?}");
}

/// The compiler checks an index with an `assert` before it projects. Without
/// the check, an index past the end is undefined.
#[test]
fn array_elements_are_indexed_in_bounds() {
    let ints = array(U32, 3);
    let repeat =
        json!({ "kind": "repeat", "operand": constant(&U32, 8), "elem_ty": U32, "count": 3 });
    let store = json!({
        "kind": "assign_place",
        "place": { "local": 0, "projection": [{ "kind": "index", "local": 1 }] },
        "value": usage(constant(&U32, 1)),
    });
    let blocks = [block(&[assign(0, repeat), store], json!({ "kind": "ret" }))];
    let run_at = |i| run(body(1, &[ints.clone(), USIZE], &blocks), &[Val::usize_val(i)], &[]).0;
    let want = Val::Array(vec![Val::u32(8), Val::u32(8), Val::u32(1)]);
    assert_eq!(run_at(2), Returned(want));
    let got = run_at(3);
    assert!(matches!(got, Undefined(_)), "{got:?}");
}

/// `[a, .., b]` patterns bind the middle by reference.
#[test]
fn subslice_patterns_bind_the_middle() {
    let ints = array(U8, 5);
    let middle = |ret: &Ty, from_end: bool, to: u64| {
        let subslice = json!({ "kind": "subslice", "from": 1, "to": to, "from_end": from_end });
        let place = json!({ "local": 1, "projection": [{ "kind": "deref" }, subslice] });
        let borrow = assign(0, json!({ "kind": "ref", "mutability": "shared", "place": place }));
        let arg = if from_end { slice(U8) } else { ints.clone() };
        let val = if from_end { slice_at(1, 0, 5) } else { ptr(1, 0) };
        let blocks = [block(&[borrow], json!({ "kind": "ret" }))];
        let tys = [ret.clone(), reference(SHARED, arg)];
        run(body(1, &tys, &blocks), &[val], &[alloc(1, SHARED, &[1, 2, 3, 4, 5])]).0
    };
    assert_eq!(middle(&reference(SHARED, array(U8, 3)), false, 4), Returned(ptr(1, 1)));
    assert_eq!(middle(&reference(SHARED, slice(U8)), true, 1), Returned(slice_at(1, 1, 3)));
}

#[test]
fn assume_and_copy_statements_are_checked() {
    let ret = json!({ "kind": "ret" });
    let assume = |cond| {
        let stmt = json!({ "kind": "intrinsic_assume", "cond": cp(1) });
        run(body(1, &[Ty::Unit, Ty::Bool], &[block(&[stmt], ret.clone())]), &[cond], &[]).0
    };
    assert_eq!(assume(Val::Bool(true)), Returned(Val::Unit));
    assert!(matches!(assume(Val::Bool(false)), Undefined(_)));

    let copy = |src_offset, count| {
        let stmt = json!({
            "kind": "intrinsic_copy_nonoverlapping",
            "elem": U16, "src": cp(1), "dst": cp(2), "count": cp(3),
        });
        let tys = [Ty::Unit, raw(SHARED, U16), raw(MUT, U16), USIZE];
        let args = [ptr(1, src_offset), ptr(1, 0), Val::usize_val(count)];
        let mem = [alloc(1, MUT, &[1, 2, 3, 4, 5, 6, 7, 8])];
        run(body(3, &tys, &[block(&[stmt], ret.clone())]), &args, &mem)
    };
    let after = vec![alloc(1, MUT, &[5, 6, 7, 8, 5, 6, 7, 8])];
    assert_eq!(copy(4, 2), (Returned(Val::Unit), after));
    assert_eq!(copy(2, 2).0, Undefined(Some(UbClass::OverlappingMemoryCopy)));
    assert_eq!(copy(6, 2).0, Undefined(Some(UbClass::OutOfBoundsMemoryAccess)));
    assert_eq!(copy(3, 1).0, Undefined(Some(UbClass::MisalignedMemoryAccess)));
}
