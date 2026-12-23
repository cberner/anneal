// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! NEON operations (`execNeonV2`, `neonLd1`, `neonSt1`, and `neonDetect` of
//! `Trusted.MirSemantics.Step.CoreDispatchV2`) in a program for aarch64, of
//! either byte order.

use super::*;

const fn vector(width: IntWidth, lanes: usize, align_log2: u32) -> Ty {
    Ty::Simd { elem: SimdElemTy::Int(IntTy { width, signed: false }), lanes, align_log2 }
}
const U8X16: Ty = vector(IntWidth::I8, 16, 4);
const U64X2: Ty = vector(IntWidth::I64, 2, 4);
const U32X2: Ty = vector(IntWidth::I32, 2, 3);
const U32X4: Ty = vector(IntWidth::I32, 4, 4);

fn u64x2(lanes: [u64; 2]) -> (Ty, Val) {
    (U64X2, Val::Array(lanes.map(Val::u64).to_vec()))
}

fn u32x2(lanes: [u32; 2]) -> (Ty, Val) {
    (U32X2, Val::Array(lanes.map(Val::u32).to_vec()))
}

fn u32x4(lanes: [u32; 4]) -> (Ty, Val) {
    (U32X4, Val::Array(lanes.map(Val::u32).to_vec()))
}

pub(super) fn neon_in(
    mem: &[Allocation],
    op: &Value,
    args: &[(Ty, Val)],
    ret: &Ty,
) -> (Got, Vec<Allocation>) {
    call_for("aarch64-unknown-linux-gnu", mem, op, args, ret)
}

pub(super) fn neon(op: &Value, args: &[(Ty, Val)], ret: &Ty) -> Got {
    neon_in(&[], op, args, ret).0
}

const A: [u64; 2] = [0x0123_4567_89ab_cdef, 0xfedc_ba98_ffff_ffff];
const B: [u64; 2] = [u64::MAX, 0x8000_0000_0000_0001];
const C: [u32; 2] = [0x89ab_cdef, u32::MAX];
const D: [u32; 2] = [3, u32::MAX];

/// An operation, its arguments, and its result.
pub(super) type Case = (Value, Vec<(Ty, Val)>, (Ty, Val));

pub(super) fn cases() -> Vec<Case> {
    let imm = |kind: &str, imm: u64| json!({ "kind": kind, "imm": imm });
    let plain = |kind: &str| json!({ "kind": kind });
    let (a, b, c, d) = (u64x2(A), u64x2(B), u32x2(C), u32x2(D));
    let e = u32x4([2, 3, u32::MAX, 5]);
    let f = u32x4([7, 11, u32::MAX - 1, 13]);
    let bytes: Vec<u8> = (1..=16).collect();
    let product = |i: usize| u64::from(C[i]) * u64::from(D[i]);
    vec![
        (
            plain("neon_reinterpret_u64_u8"),
            vec![(U8X16, u8s(&bytes))],
            u64x2([0x0807_0605_0403_0201, 0x100f_0e0d_0c0b_0a09]),
        ),
        (
            plain("neon_reinterpret_u32_u8"),
            vec![(U8X16, u8s(&bytes))],
            u32x4([0x0403_0201, 0x0807_0605, 0x0c0b_0a09, 0x100f_0e0d]),
        ),
        (plain("neon_uzp1_u32"), vec![e.clone(), f.clone()], u32x4([2, u32::MAX, 7, u32::MAX - 1])),
        (plain("neon_uzp2_u32"), vec![e.clone(), f.clone()], u32x4([3, 5, 11, 13])),
        (plain("neon_get_low_u32"), vec![e.clone()], u32x2([2, 3])),
        (plain("neon_movn_u64"), vec![a.clone()], u32x2([0x89ab_cdef, 0xffff_ffff])),
        (imm("neon_shrn_u64", 1), vec![a.clone()], u32x2([0xc4d5_e6f7, 0x7fff_ffff])),
        (imm("neon_shrn_u64", 32), vec![a.clone()], u32x2([0x0123_4567, 0xfedc_ba98])),
        (imm("neon_shr_u64", 1), vec![a.clone()], u64x2(A.map(|x| x >> 1))),
        (imm("neon_shr_u64", 63), vec![a.clone()], u64x2([0, 1])),
        (imm("neon_shr_u64", 64), vec![b.clone()], u64x2([0, 0])),
        (imm("neon_shl_u64", 0), vec![a.clone()], a.clone()),
        (imm("neon_shl_u64", 63), vec![b.clone()], u64x2([1 << 63, 1 << 63])),
        (imm("neon_ext_u64", 0), vec![a.clone(), b.clone()], a.clone()),
        (imm("neon_ext_u64", 1), vec![a.clone(), b.clone()], u64x2([A[1], B[0]])),
        (imm("neon_ext_u64", 1), vec![a.clone(), a.clone()], u64x2([A[1], A[0]])),
        (plain("neon_mull_u32"), vec![c.clone(), d.clone()], u64x2([product(0), product(1)])),
        (
            plain("neon_mlal_u32"),
            vec![b.clone(), c, d],
            u64x2([product(0) - 1, B[1].wrapping_add(product(1))]),
        ),
        (plain("neon_mlal_high_u32"), vec![b, e, f], u64x2([0xffff_fffd_0000_0001, B[1] + 65])),
        (json!({ "kind": "simd_add", "ty": U64X2 }), vec![a.clone(), a], {
            u64x2(A.map(|x| x.wrapping_add(x)))
        }),
        (json!({ "kind": "simd_splat", "ty": U32X2 }), vec![(U32, Val::u32(7))], u32x2([7, 7])),
        (
            json!({ "kind": "simd_splat", "ty": U64X2 }),
            vec![(U64, Val::u64(A[0]))],
            u64x2([A[0]; 2]),
        ),
    ]
}

#[test]
fn register_operations_compute_the_named_lanes() {
    for (op, args, (ret_ty, ret)) in cases() {
        for &target in targets::NEON_TARGETS {
            let got = call_for(target, &[], &op, &args, &ret_ty).0;
            assert_eq!(got, Returned(ret.clone()), "{op} on {target}");
        }
    }
}

/// Big-endian stdarch reverses input and output lanes around a shuffle.
/// Reinterpretation reads each word in the target's byte order.
#[test]
fn big_endian_registers_follow_stdarch_lane_order() {
    let mut differences = Vec::new();
    for (op, args, (ret_ty, little)) in cases() {
        let (got, _) = call_for(BIG_ENDIAN, &[], &op, &args, &ret_ty);
        if got != Returned(little) {
            differences.push((op, got));
        }
    }
    let reinterpreted = u64x2([0x0102_0304_0506_0708, 0x090a_0b0c_0d0e_0f10]).1;
    let words = u32x4([0x0102_0304, 0x0506_0708, 0x090a_0b0c, 0x0d0e_0f10]).1;
    let extracted = u64x2([B[1], A[0]]).1;
    assert_eq!(
        differences,
        [
            (json!({ "kind": "neon_reinterpret_u64_u8" }), Returned(reinterpreted)),
            (json!({ "kind": "neon_reinterpret_u32_u8" }), Returned(words)),
            (json!({ "kind": "neon_uzp1_u32" }), Returned(u32x4([11, 13, 3, 5]).1)),
            (json!({ "kind": "neon_uzp2_u32" }), Returned(u32x4([7, u32::MAX - 1, 2, u32::MAX]).1)),
            (json!({ "kind": "neon_get_low_u32" }), Returned(u32x2([u32::MAX, 5]).1)),
            (json!({ "kind": "neon_ext_u64", "imm": 1 }), Returned(extracted)),
            (json!({ "kind": "neon_mlal_high_u32" }), Returned(u64x2([13, B[1] + 33]).1)),
        ]
    );
}

/// `vld1q_u8` keeps the bytes in the order of memory, and `vld1q_u64` and
/// `vst1q_u64` transfer lanes in the byte order of the machine.
#[test]
fn big_endian_transfers_use_the_byte_order_of_the_machine() {
    let bytes: Vec<u8> = (0..17).collect();
    let mem = [alloc(1, SHARED, &bytes)];
    let load = |ty: &Ty, elem| {
        let op = json!({ "kind": "neon_ld1", "ty": ty });
        call_for(BIG_ENDIAN, &mem, &op, &[(raw(SHARED, elem), ptr(1, 1))], ty).0
    };
    let words = u64x2([0x0102_0304_0506_0708, 0x090a_0b0c_0d0e_0f10]);
    assert_eq!(load(&U8X16, U8), Returned(u8s(&bytes[1..])));
    assert_eq!(load(&U64X2, U64), Returned(words.1.clone()));

    let op = json!({ "kind": "neon_st1", "ty": U64X2 });
    let args = [(raw(MUT, U64), ptr(1, 1)), words];
    let stored = call_for(BIG_ENDIAN, &[alloc(1, MUT, &[0; 17])], &op, &args, &Ty::Unit);
    assert_eq!(stored, (Returned(Val::Unit), vec![alloc(1, MUT, &bytes)]));
}

#[test]
fn register_operations_have_one_signature() {
    let signed = SimdElemTy::Int(IntTy { width: IntWidth::I32, signed: true });
    let vectors = [
        (U8X16, u8s(&[1; 16])),
        u64x2(A),
        u32x2(C),
        u32x4([1; 4]),
        (vector(IntWidth::I32, 4, 3), u32x4([1; 4]).1),
        (Ty::Simd { elem: signed, lanes: 4, align_log2: 4 }, Val::Array(vec![Val::i32(1); 4])),
    ];
    for (op, args, (ret_ty, _)) in cases() {
        for other in vectors.iter().filter(|(ty, _)| *ty != ret_ty) {
            assert_eq!(neon(&op, &args, &other.0), Unsupported, "{op} -> {:?}", other.0);
        }
        for i in 0..args.len() {
            for other in vectors.iter().filter(|(ty, _)| *ty != args[i].0) {
                let mut args = args.clone();
                args[i] = other.clone();
                assert_eq!(neon(&op, &args, &ret_ty), Unsupported, "{op} {i} {:?}", other.0);
            }
        }
        assert_eq!(neon(&op, &args[1..], &ret_ty), Unsupported, "{op} without an argument");
    }
}

#[test]
fn immediates_outside_the_intrinsic_are_unsupported() {
    let args = [u64x2(A), u64x2(B)];
    for (kind, imms, args, ret) in [
        ("neon_shrn_u64", [0, 33], &args[..1], U32X2),
        ("neon_shr_u64", [0, 65], &args[..1], U64X2),
        ("neon_shl_u64", [64, 255], &args[..1], U64X2),
        ("neon_ext_u64", [2, 3], &args[..], U64X2),
    ] {
        for imm in imms {
            let op = json!({ "kind": kind, "imm": imm });
            assert_eq!(neon(&op, args, &ret), Unsupported, "{kind} {imm}");
        }
    }
}

#[test]
fn loads_and_stores_go_through_an_unaligned_lane_pointer() {
    let ld1 = |ty: &Ty| json!({ "kind": "neon_ld1", "ty": ty });
    let st1 = |ty: &Ty| json!({ "kind": "neon_st1", "ty": ty });
    let bytes: Vec<u8> = (0..17).collect();
    let mem = alloc(1, SHARED, &bytes);
    let load = |ty: &Ty, pointer: Ty, offset, mem: &Allocation| {
        neon_in(std::slice::from_ref(mem), &ld1(ty), &[(pointer, ptr(1, offset))], ty).0
    };
    let words = u64x2([0x0807_0605_0403_0201, 0x100f_0e0d_0c0b_0a09]).1;
    assert_eq!(load(&U8X16, raw(SHARED, U8), 1, &mem), Returned(u8s(&bytes[1..])));
    assert_eq!(load(&U64X2, raw(SHARED, U64), 1, &mem), Returned(words.clone()));
    let out_of_bounds = Undefined(Some(UbClass::OutOfBoundsMemoryAccess));
    assert_eq!(load(&U64X2, raw(SHARED, U64), 2, &mem), out_of_bounds);
    let mut hole = mem.clone();
    hole.bytes[16] = AllocByte::Uninit;
    let uninit = Undefined(Some(UbClass::UninitMemoryRead));
    assert_eq!(load(&U8X16, raw(SHARED, U8), 1, &hole), uninit);
    // `vector_loads_accept_a_marked_byte_and_keep_the_mark` in
    // `xxh3_profile_v2.rs`
    // covers the bodies that may read a marked byte.
    let mut marked = mem.clone();
    marked.bytes[16] = AllocByte::Init { byte: 16, prov: Some(1) };
    assert_eq!(load(&U8X16, raw(SHARED, U8), 1, &marked), Unsupported);
    for (ty, pointer) in [
        (&U64X2, raw(MUT, U64)),
        (&U64X2, raw(SHARED, U8)),
        (&U64X2, raw(SHARED, U64X2)),
        (&U8X16, raw(SHARED, U64)),
        (&U32X2, raw(SHARED, U32)),
    ] {
        assert_eq!(load(ty, pointer.clone(), 1, &mem), Unsupported, "{ty:?} {pointer:?}");
    }

    let store = |vector: (Ty, Val), pointer: Ty, offset, target: Allocation| {
        let op = st1(&vector.0);
        neon_in(&[target], &op, &[(pointer, ptr(1, offset)), vector], &Ty::Unit)
    };
    let zeros = alloc(1, MUT, &[0; 17]);
    let stored = (Returned(Val::Unit), vec![alloc(1, MUT, &bytes)]);
    assert_eq!(store((U64X2, words.clone()), raw(MUT, U64), 1, zeros.clone()), stored);
    let read_only = Undefined(Some(UbClass::WriteToReadOnlyMemory));
    assert_eq!(store((U64X2, words.clone()), raw(MUT, U64), 1, mem).0, read_only);
    for (vector, pointer) in [
        ((U64X2, words.clone()), raw(SHARED, U64)),
        ((U64X2, words), raw(MUT, U8)),
        ((U8X16, u8s(&[1; 16])), raw(MUT, U8)),
    ] {
        let context = format!("{:?} {pointer:?}", vector.0);
        assert_eq!(store(vector, pointer, 1, zeros.clone()).0, Unsupported, "{context}");
    }
}

/// `Trusted.MirSemantics.targetMachineAdmittedV2` and `neonDetect`.
#[test]
fn neon_needs_a_neon_target_and_the_detector_has_no_answer() {
    let detect = json!({ "kind": "neon_detect" });
    assert_eq!(neon(&detect, &[], &Ty::Bool), Unsupported);
    let x86 = json!({ "kind": "x86_detect", "feature": "avx512f" });
    assert_eq!(neon(&x86, &[], &Ty::Bool), Unsupported);

    let mem = [alloc(1, SHARED, &[0; 16])];
    let load = (
        json!({ "kind": "neon_ld1", "ty": U8X16 }),
        vec![(raw(SHARED, U8), ptr(1, 0))],
        (U8X16, u8s(&[0; 16])),
    );
    for (op, args, (ret_ty, ret)) in cases().into_iter().chain([load]) {
        assert_eq!(neon_in(&mem, &op, &args, &ret_ty).0, Returned(ret.clone()), "{op}");
        let portable = op["kind"].as_str().unwrap().starts_with("simd_");
        let want = if portable { Returned(ret) } else { Unsupported };
        for target in [X86_64, "aarch64-unknown-none-softfloat"] {
            let got = call_for(target, &mem, &op, &args, &ret_ty).0;
            assert_eq!(got, want, "{op} on {target}");
        }
    }
}
