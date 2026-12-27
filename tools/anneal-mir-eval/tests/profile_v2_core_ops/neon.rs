// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! NEON operations (`execNeonV2`, `neonLd1`, `neonSt1`, and `neonDetect` of
//! `Trusted.MirSemantics.Step.CoreDispatchV2`) in a program for aarch64.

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

/// Run one core call in a program for `target`.
fn run_for(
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
    let mut program = program(&[body(args.len(), &local_tys, &blocks)]);
    program["target"] = json!(target);
    let vals: Vec<Val> = args.iter().map(|(_, val)| val.clone()).collect();
    run_program(&program, &vals, mem)
}

fn neon_in(mem: &[Allocation], op: &Value, args: &[(Ty, Val)], ret: &Ty) -> (Got, Vec<Allocation>) {
    run_for("aarch64-unknown-linux-gnu", mem, op, args, ret)
}

fn neon(op: &Value, args: &[(Ty, Val)], ret: &Ty) -> Got {
    neon_in(&[], op, args, ret).0
}

const A: [u64; 2] = [0x0123_4567_89ab_cdef, 0xfedc_ba98_ffff_ffff];
const B: [u64; 2] = [u64::MAX, 0x8000_0000_0000_0001];
const C: [u32; 2] = [0x89ab_cdef, u32::MAX];
const D: [u32; 2] = [3, u32::MAX];

/// An operation, its arguments, and its result.
type Case = (Value, Vec<(Ty, Val)>, (Ty, Val));

fn cases() -> Vec<Case> {
    let imm = |kind: &str, imm: u64| json!({ "kind": kind, "imm": imm });
    let plain = |kind: &str| json!({ "kind": kind });
    let (a, b, c, d) = (u64x2(A), u64x2(B), u32x2(C), u32x2(D));
    let bytes: Vec<u8> = (1..=16).collect();
    let product = |i: usize| u64::from(C[i]) * u64::from(D[i]);
    let (e, f) = (u32x4([1, 2, C[0], C[1]]), u32x4([5, 6, D[0], D[1]]));
    vec![
        (
            plain("neon_reinterpret_u32_u8"),
            vec![(U8X16, u8s(&bytes))],
            u32x4([0x0403_0201, 0x0807_0605, 0x0c0b_0a09, 0x100f_0e0d]),
        ),
        (plain("neon_uzp1_u32"), vec![e.clone(), f.clone()], u32x4([1, C[0], 5, D[0]])),
        (plain("neon_uzp2_u32"), vec![e.clone(), f.clone()], u32x4([2, C[1], 6, D[1]])),
        (plain("neon_get_low_u32"), vec![e.clone()], u32x2([1, 2])),
        (
            plain("neon_mlal_high_u32"),
            vec![b.clone(), e, f],
            u64x2([product(0) - 1, B[1].wrapping_add(product(1))]),
        ),
        (
            plain("neon_reinterpret_u64_u8"),
            vec![(U8X16, u8s(&bytes))],
            u64x2([0x0807_0605_0403_0201, 0x100f_0e0d_0c0b_0a09]),
        ),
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
        (plain("neon_mull_u32"), vec![c.clone(), d.clone()], u64x2([product(0), product(1)])),
        (
            plain("neon_mlal_u32"),
            vec![b, c, d],
            u64x2([product(0) - 1, B[1].wrapping_add(product(1))]),
        ),
        (json!({ "kind": "simd_add", "ty": U64X2 }), vec![a.clone(), a], {
            u64x2(A.map(|x| x.wrapping_add(x)))
        }),
        (json!({ "kind": "simd_splat", "ty": U32X2 }), vec![(U32, Val::u32(7))], u32x2([7, 7])),
    ]
}

#[test]
fn register_operations_compute_the_named_lanes() {
    for (op, args, (ret_ty, ret)) in cases() {
        assert_eq!(neon(&op, &args, &ret_ty), Returned(ret), "{op}");
    }
}

#[test]
fn register_operations_have_one_signature() {
    let vectors = [(U8X16, u8s(&[1; 16])), u64x2(A), u32x2(C), u32x4([1, 2, 3, 4])];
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
fn neon_needs_an_aarch64_program_and_the_detector_has_no_answer() {
    let detect = json!({ "kind": "neon_detect" });
    assert_eq!(neon(&detect, &[], &Ty::Bool), Unsupported);
    let x86 = json!({ "kind": "x86_detect", "avx512f": true });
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
        assert_eq!(run_for("x86_64-unknown-linux-gnu", &mem, &op, &args, &ret_ty).0, want, "{op}");
    }
}
