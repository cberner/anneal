// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! x86 intrinsics on bytes and masks (`Trusted.MirSemantics.execX86OpV2`).

use super::*;

const fn vector(lanes: usize, align_log2: u32) -> Ty {
    let elem = SimdElemTy::Int(IntTy { width: IntWidth::I64, signed: true });
    Ty::Simd { elem, lanes, align_log2 }
}
pub const XMM: Ty = vector(2, 4);
pub const YMM: Ty = vector(4, 5);
pub const ZMM: Ty = vector(8, 6);
const I8: Ty = int(IntWidth::I8, true);

/// The vector with these bytes.
pub fn bytes(bytes: &[u8]) -> (Ty, Val) {
    let ty = match bytes.len() {
        16 => XMM,
        32 => YMM,
        64 => ZMM,
        n => panic!("no vector has {n} bytes"),
    };
    let lanes = bytes.as_chunks().0.iter().map(|lane| Val::i64(i64::from_le_bytes(*lane)));
    (ty, Val::Array(lanes.collect()))
}

pub fn byte(x: u8) -> (Ty, Val) {
    (I8, Val::i8(x as i8))
}

pub fn u32_arg(x: u32) -> (Ty, Val) {
    (U32, Val::u32(x))
}

pub fn mask(k: u64) -> (Ty, Val) {
    (U64, Val::u64(k))
}

pub fn x86(name: &str) -> Value {
    json!({ "kind": "x86", "op": { "kind": name } })
}

pub fn sized(name: &str, vector: &str) -> Value {
    json!({ "kind": "x86", "op": { "kind": name, "vector": vector } })
}

pub fn affine(imm: u64) -> Value {
    json!({ "kind": "x86", "op": { "kind": "mm512_gf2p8affine_epi64_epi8", "imm": imm } })
}

/// An operation without memory access, its arguments, and its result.
pub type Case = (Value, Vec<(Ty, Val)>, (Ty, Val));

pub fn cases() -> Vec<Case> {
    let count = |n: u8| (0..n).collect::<Vec<u8>>();
    // An index selects a byte of its own 16-byte block. Bits 4 to 6 are
    // ignored, and bit 7 clears the result.
    let indices = [0, 1, 15, 0x80, 0x0f, 0x10, 0x7f, 0xff, 2, 3, 4, 5, 6, 7, 8, 0x49];
    let picked = [0, 1, 15, 0, 15, 0, 15, 0, 2, 3, 4, 5, 6, 7, 8, 9];
    let blocks = |n: usize| {
        (0..n)
            .flat_map(|b| {
                let at = |(i, pick): (usize, &u8)| {
                    if indices[i] < 0x80 { 16 * b as u8 + pick } else { 0 }
                };
                picked.iter().enumerate().map(at).collect::<Vec<u8>>()
            })
            .collect::<Vec<u8>>()
    };
    let shuffle = |vector, n: usize| {
        let a = bytes(&count(16 * n as u8));
        (sized("shuffle_epi8", vector), vec![a, bytes(&indices.repeat(n))], bytes(&blocks(n)))
    };
    let set1 = |vector, n| (sized("set1_epi8", vector), vec![byte(0xfe)], bytes(&vec![0xfe; n]));

    let (a, mut b) = (count(32), count(32));
    (b[0], b[15], b[16], b[31]) = (0x80, 0xf0, 0, 0x9f);
    let not_and: Vec<u8> = a.iter().zip(&b).map(|(a, b)| !a & b).collect();
    let mut equal = vec![255; 32];
    (equal[0], equal[15], equal[16], equal[31]) = (0, 0, 0, 0);

    // Matrices of GF(2) that keep a byte and that reverse its bits.
    let (keep, reverse) = (0x0102_0408_1020_4080_u64, 0x8040_2010_0804_0201);
    let matrices: Vec<u8> =
        [keep, reverse].repeat(4).iter().flat_map(|m| m.to_le_bytes()).collect();
    let x: Vec<u8> = (0..64_u8).map(|i| i.wrapping_mul(37) ^ 5).collect();
    let affine_case = |imm: u8| {
        let map = |(i, x): (usize, &u8)| if i / 8 % 2 == 0 { *x } else { x.reverse_bits() };
        let want: Vec<u8> = x.iter().enumerate().map(|x| map(x) ^ imm).collect();
        (affine(imm.into()), vec![bytes(&x), bytes(&matrices)], bytes(&want))
    };

    let mut masked = vec![0; 64];
    (masked[0], masked[9], masked[63]) = (1, 10, 64);
    let one_to_64: Vec<u8> = (1..=64).collect();

    let mut all = vec![
        set1("m128i", 16),
        set1("m256i", 32),
        set1("m512i", 64),
        shuffle("m128i", 1),
        shuffle("m256i", 2),
        shuffle("m512i", 4),
        (x86("mm256_andnot_si256"), vec![bytes(&a), bytes(&b)], bytes(&not_and)),
        (x86("mm256_cmpeq_epi8"), vec![bytes(&a), bytes(&b)], bytes(&equal)),
        (x86("mm512_broadcast_i32x4"), vec![bytes(&count(16))], bytes(&count(16).repeat(4))),
        (
            x86("mm512_maskz_mov_epi8"),
            vec![mask(1 << 63 | 1 << 9 | 1), bytes(&one_to_64)],
            bytes(&masked),
        ),
        affine_case(0),
        affine_case(0x63),
        affine_case(0xff),
    ];
    let a = 0x89ab_cdef;
    for (control, want) in [
        (0x0804, 0xde),
        (0xffff_0804, 0xde),
        (0x201c, 0x8),
        (0x2000, a),
        (0xff00, a),
        (0x0020, 0),
        (0xff20, 0),
        (0xffff, 0),
        (0x0010, 0),
    ] {
        all.push((x86("bextr2_u32"), vec![u32_arg(a), u32_arg(control)], u32_arg(want)));
    }
    all
}

#[test]
fn operations_compute_every_byte() {
    for (op, args, (ret_ty, ret)) in cases() {
        assert_eq!(call(op.clone(), &args, &ret_ty), Returned(ret), "{op} {args:?}");
    }
}

#[test]
fn operations_have_one_signature() {
    let others = [
        bytes(&[1; 16]),
        bytes(&[1; 32]),
        bytes(&[1; 64]),
        byte(1),
        u32_arg(1),
        mask(1),
        (int(IntWidth::I32, true), Val::i32(1)),
        (int(IntWidth::I64, true), Val::i64(1)),
    ];
    for (op, args, (ret_ty, _)) in cases() {
        for (other, _) in others.iter().filter(|(ty, _)| *ty != ret_ty) {
            assert_eq!(call(op.clone(), &args, other), Unsupported, "{op} -> {other:?}");
        }
        for i in 0..args.len() {
            for other in others.iter().filter(|(ty, _)| *ty != args[i].0) {
                let mut args = args.clone();
                args[i] = other.clone();
                assert_eq!(call(op.clone(), &args, &ret_ty), Unsupported, "{op} {i} {:?}", other.0);
            }
        }
        assert_eq!(call(op.clone(), &args[1..], &ret_ty), Unsupported, "{op} lacks an argument");
        let extra = [&args[..], &args[..1]].concat();
        assert_eq!(call(op.clone(), &extra, &ret_ty), Unsupported, "{op} with one too many");
    }
}

/// The operations mean the same in a program for any x86 target, and no other
/// target has them.
#[test]
fn every_target_has_them_or_refuses_them() {
    let (load, store) = (x86("mm512_maskz_loadu_epi8"), x86("mm512_mask_storeu_epi8"));
    for target in super::x86_dispatch::TARGETS {
        let x86 = target.starts_with("x86_64") || target.starts_with("i686");
        let want = |got: Val| if x86 { Returned(got) } else { Unsupported };
        for (op, args, (ret_ty, ret)) in cases() {
            assert_eq!(call_for(target, &[], &op, &args, &ret_ty).0, want(ret), "{op} {target}");
        }
        // A pointer just below the start wraps to it, whatever its width.
        let mem = [alloc(1, MUT, &[7; 2])];
        let bits = program_for(target, json!({}))["pointer_width_bits"].as_u64().unwrap();
        let below = |mutability| (raw(mutability, I8), ptr(1, u64::MAX >> (64 - bits)));
        let mut loaded = [0; 64];
        loaded[1] = 7;
        let got = call_for(target, &mem, &load, &[mask(0b10), below(SHARED)], &ZMM).0;
        assert_eq!(got, want(bytes(&loaded).1), "{target}");
        let args = [below(MUT), mask(0b100), bytes(&[9; 64])];
        let (got, after) = call_for(target, &mem, &store, &args, &Ty::Unit);
        assert_eq!(got, want(Val::Unit), "{target}");
        if x86 {
            assert_eq!(after, [alloc(1, MUT, &[7, 9])], "{target}");
        }
    }
}

#[test]
fn immediates_of_more_than_eight_bits_are_unsupported() {
    let args = [bytes(&[1; 64]), bytes(&[1; 64])];
    assert!(matches!(call(affine(255), &args, &ZMM), Returned(_)));
    for imm in [256, 0x163] {
        assert_eq!(call(affine(imm), &args, &ZMM), Unsupported, "{imm}");
    }
}

/// `_mm_srli_epi64`, `_mm256_setzero_si256`, and the `and`, `xor`, and `set1`
/// intrinsics of `raptorq` use operations that exist for other types too.
#[test]
fn shared_operations_accept_the_x86_vectors() {
    let (x, y) = ([0x8000_0000_0000_00f1_u64, 0x10], [0xff, 0xffff_ffff_ffff_ffff]);
    let v = |lanes: [u64; 2]| bytes(&lanes.map(u64::to_le_bytes).concat());
    let shift = |kind: &str, imm: u64| json!({ "kind": kind, "ty": XMM, "imm": imm });
    for (imm, want) in [(4, x.map(|x| x >> 4)), (63, [1, 0]), (64, [0, 0]), (255, [0, 0])] {
        let got = call(shift("x86_srli_epi64", imm), &[v(x)], &XMM);
        assert_eq!(got, Returned(v(want).1), "{imm}");
    }
    // Capture maps no other intrinsic to these operations.
    for op in [shift("x86_srli_epi64", 256), shift("x86_slli_epi64", 4)] {
        assert_eq!(call(op.clone(), &[v(x)], &XMM), Unsupported, "{op}");
    }
    let and = call(json!({ "kind": "simd_and", "ty": XMM }), &[v(x), v(y)], &XMM);
    assert_eq!(and, Returned(v([0xf1, 0x10]).1));

    let zeroed = |ty: &Ty| json!({ "kind": "mem_zeroed", "ty": ty });
    assert_eq!(call(zeroed(&YMM), &[], &YMM), Returned(bytes(&[0; 32]).1));
    assert_eq!(call(zeroed(&YMM), &[], &ZMM), Unsupported);
    assert_eq!(call(zeroed(&YMM), &[bytes(&[1; 32])], &YMM), Unsupported);
}

const NULL: Val = Val::Ptr(PtrVal { alloc_id: None, offset_bytes: 0, width: IntWidth::Isize });

#[test]
fn masked_loads_read_only_the_selected_bytes() {
    let load = |mem: &Allocation, k: u64, p: Val| {
        let args = [mask(k), (raw(SHARED, I8), p)];
        call_in(std::slice::from_ref(mem), x86("mm512_maskz_loadu_epi8"), &args, &ZMM).0
    };
    let mem = alloc(1, SHARED, &[10, 11, 12, 13, 14]);
    let want = |selected: &[(usize, u8)]| {
        let mut out = [0; 64];
        for &(i, byte) in selected {
            out[i] = byte;
        }
        Returned(bytes(&out).1)
    };
    assert_eq!(load(&mem, 0b1111, ptr(1, 1)), want(&[(0, 11), (1, 12), (2, 13), (3, 14)]));
    assert_eq!(load(&mem, 0b1001, ptr(1, 1)), want(&[(0, 11), (3, 14)]));
    let out_of_bounds = Undefined(Some(UbClass::OutOfBoundsMemoryAccess));
    assert_eq!(load(&mem, 0b1_0000, ptr(1, 1)), out_of_bounds);
    assert_eq!(load(&mem, 1 << 63, ptr(1, 1)), out_of_bounds);
    // `wrapping_offset` may lead back into the allocation.
    assert_eq!(load(&mem, 0b110, ptr(1, u64::MAX)), want(&[(1, 10), (2, 11)]));
    assert_eq!(load(&mem, 0b111, ptr(1, u64::MAX)), out_of_bounds);

    // Without a selected byte, any pointer will do.
    assert_eq!(load(&mem, 0, NULL), want(&[]));
    assert_eq!(load(&mem, 0, ptr(9, 100)), want(&[]));
    let no_allocation = Undefined(Some(UbClass::NullOrNoProvPtrAccess));
    assert_eq!(load(&mem, 1 << 40, NULL), no_allocation);

    let mut other = mem.clone();
    other.bytes[2] = AllocByte::Uninit;
    assert_eq!(load(&other, 0b010, ptr(1, 1)), Undefined(Some(UbClass::UninitMemoryRead)));
    assert_eq!(load(&other, 0b101, ptr(1, 1)), want(&[(0, 11), (2, 13)]));
    other.bytes[2] = AllocByte::Init { byte: 12, prov: Some(1) };
    assert_eq!(load(&other, 0b010, ptr(1, 1)), Unsupported);
    assert_eq!(load(&other, 0b101, ptr(1, 1)), want(&[(0, 11), (2, 13)]));
    other.live = false;
    let freed = Undefined(Some(UbClass::DanglingOrUnknownAllocAccess));
    assert_eq!(load(&other, 1, ptr(1, 1)), freed);
}

#[test]
fn masked_stores_write_only_the_selected_bytes() {
    let data: Vec<u8> = (100..164).collect();
    let store = |mem: &Allocation, k: u64, p: Val| {
        let args = [(raw(MUT, I8), p), mask(k), bytes(&data)];
        let op = x86("mm512_mask_storeu_epi8");
        call_in(std::slice::from_ref(mem), op, &args, &Ty::Unit)
    };
    let mem = alloc(1, MUT, &[10, 11, 12, 13, 14]);
    let wrote = |bytes: &[u8]| (Returned(Val::Unit), vec![alloc(1, MUT, bytes)]);
    assert_eq!(store(&mem, 0b1111, ptr(1, 1)), wrote(&[10, 100, 101, 102, 103]));
    assert_eq!(store(&mem, 0b1001, ptr(1, 1)), wrote(&[10, 100, 12, 13, 103]));
    assert_eq!(store(&mem, 0b110, ptr(1, u64::MAX)), wrote(&[101, 102, 12, 13, 14]));
    assert_eq!(store(&mem, 0, NULL), wrote(&[10, 11, 12, 13, 14]));

    let out_of_bounds = Undefined(Some(UbClass::OutOfBoundsMemoryAccess));
    assert_eq!(store(&mem, 0b1_1111, ptr(1, 1)).0, out_of_bounds);
    let no_allocation = Undefined(Some(UbClass::NullOrNoProvPtrAccess));
    assert_eq!(store(&mem, 1 << 63, NULL).0, no_allocation);
    let read_only = alloc(1, SHARED, &[10, 11, 12, 13, 14]);
    let refused = Undefined(Some(UbClass::WriteToReadOnlyMemory));
    assert_eq!(store(&read_only, 1, ptr(1, 1)).0, refused);
    assert_eq!(store(&read_only, 0, ptr(1, 1)).0, Returned(Val::Unit));

    // A store replaces bytes of any kind.
    let mut other = mem.clone();
    other.bytes[1] = AllocByte::Uninit;
    other.bytes[2] = AllocByte::Init { byte: 0, prov: Some(1) };
    assert_eq!(store(&other, 0b11, ptr(1, 1)), wrote(&[10, 100, 101, 13, 14]));
}

#[test]
fn masked_accesses_have_one_signature() {
    let mem = [alloc(1, MUT, &[7; 64])];
    let p = |mutability, elem| (raw(mutability, elem), ptr(1, 0));
    let (load, store) = (x86("mm512_maskz_loadu_epi8"), x86("mm512_mask_storeu_epi8"));
    let (k, a) = (mask(u64::MAX), bytes(&[1; 64]));
    let run = |op: &Value, args: &[(Ty, Val)], ret: &Ty| call_in(&mem, op.clone(), args, ret).0;
    assert!(matches!(run(&load, &[k.clone(), p(SHARED, I8)], &ZMM), Returned(_)));
    assert!(matches!(run(&store, &[p(MUT, I8), k.clone(), a.clone()], &Ty::Unit), Returned(_)));
    for pointer in [p(MUT, I8), p(SHARED, U8), p(SHARED, ZMM)] {
        assert_eq!(run(&load, &[k.clone(), pointer.clone()], &ZMM), Unsupported, "{pointer:?}");
    }
    for pointer in [p(SHARED, I8), p(MUT, U8), p(MUT, ZMM)] {
        let args = [pointer, k.clone(), a.clone()];
        assert_eq!(run(&store, &args, &Ty::Unit), Unsupported, "{:?}", args[0]);
    }
    assert_eq!(run(&load, &[k.clone(), p(SHARED, I8)], &YMM), Unsupported);
    assert_eq!(run(&load, &[p(SHARED, I8), k.clone()], &ZMM), Unsupported);
    let short = bytes(&[1; 32]);
    assert_eq!(run(&store, &[p(MUT, I8), k.clone(), short], &Ty::Unit), Unsupported);
    assert_eq!(run(&store, &[p(MUT, I8), k, a], &ZMM), Unsupported);
}
