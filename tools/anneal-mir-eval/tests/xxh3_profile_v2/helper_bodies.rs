// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Captured helper bodies: the word result of issue #45, the vector loads of
//! issue #44, and the kernels of each backend against independent references.

use super::{variants::aarch64, *};

/// Run a body that returns a value and touches no memory.
fn value_of(name: &str, args: &[Val]) -> Val {
    let (ret, mem) = returned(run(name, SCALAR, args, vec![]));
    assert_eq!(mem, []);
    ret
}

/// The word result of issue #45: the low word of the 128-bit product xor its
/// high word.
#[test]
fn mul128_and_xor_folds_the_full_product() {
    let words = [0, 1, 7, u64::from(u32::MAX), 1 << 32, 1 << 63, 0x9e37_79b1_85eb_ca8d, u64::MAX];
    for x in words {
        for y in words {
            let product = u128::from(x) * u128::from(y);
            let want = product as u64 ^ (product >> 64) as u64;
            assert_eq!(value_of("mul128_and_xor", &[Val::u64(x), Val::u64(y)]), Val::u64(want));
        }
    }
    assert_eq!(value_of("mul128_and_xor", &[Val::u64(1), Val::u64(7)]), Val::u64(7));
    assert_eq!(
        value_of("mul128_and_xor", &[Val::u64(u64::MAX), Val::u64(u64::MAX)]),
        Val::u64(u64::MAX)
    );
}

/// The vector loads of issue #44: `size - 1` zero bytes and then byte 7, which
/// carries provenance `mark`. `tests/itree_diff/tests/xxh3/ArrayLoads.lean.in`
/// checks the same runs against the Lean semantics.
fn last_byte_input(size: usize, mark: Option<u64>) -> Allocation {
    let mut bytes = init(&vec![0; size - 1]);
    bytes.push(AllocByte::Init { byte: 7, prov: mark });
    Allocation { alloc_id: 1, align_log2: 0, mutability: MUT, bytes, live: true }
}

#[test]
fn vector_loads_accept_a_marked_byte_and_keep_the_mark() {
    for (name, lanes) in [("load_bytes_avx2", 4), ("load_bytes_avx512", 8)] {
        let mut want = vec![0; lanes];
        want[lanes - 1] = 0x0700_0000_0000_0000;
        for mark in [Some(1), None] {
            let input = last_byte_input(lanes * 8, mark);
            let (ret, mem) = returned(run(name, SCALAR, &[thin(1)], vec![input.clone()]));
            assert_eq!(ret, vector(&want), "{name} with mark {mark:?}");
            assert_eq!(mem, [input], "{name} with mark {mark:?}");
        }
    }
    for mark in [Some(1), None] {
        // `&[u64; 2]` needs an aligned allocation.
        let input = Allocation { align_log2: 3, ..last_byte_input(16, mark) };
        let mut bytes = [0; 16];
        bytes[15] = 7;
        let bytes = Val::Array(bytes.map(Val::u8).to_vec());
        for (name, want) in
            [("load_bytes_neon", bytes), ("load_u64s_neon", uint64x2([0, 0x0700_0000_0000_0000]))]
        {
            let got = returned(run_in(aarch64(), name, SCALAR, &[thin(1)], vec![input.clone()]));
            assert_eq!(got, (want, vec![input.clone()]), "{name} with mark {mark:?}");
        }
    }
}

fn uint64x2(lanes: [u64; 2]) -> Val {
    Val::Array(lanes.map(Val::u64).to_vec())
}

#[test]
fn array_transfers_preserve_lanes_and_bytes() {
    let words: Vec<u64> = (1..=8).map(|i| 0x0102_0304_0506_0708_u64.wrapping_mul(i)).collect();
    for (isa, lanes) in [("avx2", 4), ("avx512", 8)] {
        let words = &words[..lanes];
        for (elem, align) in [("bytes", 0), ("u64s", 3)] {
            let source = alloc(1, align, SHARED, &u64s(words));
            let load = format!("load_{elem}_{isa}");
            let (ret, mem) = returned(run(&load, SCALAR, &[thin(1)], vec![source.clone()]));
            assert_eq!((ret, mem), (vector(words), vec![source.clone()]), "{load}");

            let store = format!("store_{elem}_{isa}");
            let target = alloc(1, align, MUT, &vec![0xaa; lanes * 8]);
            let args = [thin(1), vector(words)];
            let (ret, mem) = returned(run(&store, SCALAR, &args, vec![target]));
            assert_eq!(ret, Val::Unit, "{store}");
            assert_eq!(mem, [alloc(1, align, MUT, &u64s(words))], "{store}");
        }
    }
    let words = [words[0], words[1]];
    let source = alloc(1, 3, SHARED, &u64s(&words));
    let load = run_in(aarch64(), "load_u64s_neon", SCALAR, &[thin(1)], vec![source.clone()]);
    assert_eq!(returned(load), (uint64x2(words), vec![source]));
    let args = [thin(1), uint64x2(words)];
    let target = alloc(1, 3, MUT, &[0xaa; 16]);
    let store = run_in(aarch64(), "store_u64s_neon", SCALAR, &args, vec![target]);
    assert_eq!(returned(store), (Val::Unit, vec![alloc(1, 3, MUT, &u64s(&words))]));
}

const PRIME32_1: u64 = 0x9e37_79b1;
/// Operands whose lanes differ in both halves and make the products carry.
fn words(seed: u64) -> [u64; 8] {
    std::array::from_fn(|i| {
        let x = (seed + i as u64).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        x ^ x >> 29
    })
}

/// Run a kernel that updates `accumulators` through its first argument and
/// reads the 64-byte arrays `inputs` through the others.
fn updated(program: &Program, name: &str, accumulators: [u64; 8], inputs: &[[u64; 8]]) -> Vec<u8> {
    let mut mem = vec![alloc(1, 3, MUT, &u64s(&accumulators))];
    mem.extend((2..).zip(inputs).map(|(id, words)| alloc(id, 0, SHARED, &u64s(words))));
    let args: Vec<Val> = (1..=mem.len() as u64).map(thin).collect();
    let (ret, after) = returned(run_in(program, name, SCALAR, &args, mem.clone()));
    assert_eq!(ret, Val::Unit, "{name}");
    assert_eq!(after[1..], mem[1..], "{name} changed an input");
    after[0]
        .bytes
        .iter()
        .map(|b| match b {
            AllocByte::Init { byte, prov: None } => *byte,
            other => panic!("{name} left {other:?}"),
        })
        .collect()
}

#[test]
fn stripe_kernels_match_the_reference_in_every_backend() {
    for seed in [1, 9, 1 << 40] {
        let (acc, data, secret) = (words(seed), words(seed + 8), words(seed + 16));

        let mut accumulated = acc;
        for i in 0..8 {
            let key = data[i] ^ secret[i];
            accumulated[i ^ 1] = accumulated[i ^ 1].wrapping_add(data[i]);
            accumulated[i] = accumulated[i].wrapping_add((key & 0xffff_ffff) * (key >> 32));
        }
        let scrambled: [u64; 8] =
            std::array::from_fn(|i| (acc[i] ^ acc[i] >> 47 ^ secret[i]).wrapping_mul(PRIME32_1));
        for (program, backend) in [
            (program(), "generic"),
            (program(), "avx2"),
            (program(), "avx512"),
            (aarch64(), "neon"),
        ] {
            let name = format!("accumulate_stripe_{backend}");
            let got = updated(program, &name, acc, &[data, secret]);
            assert_eq!(got, u64s(&accumulated), "{name}");
            let name = format!("scramble_accumulators_{backend}");
            assert_eq!(updated(program, &name, acc, &[secret]), u64s(&scrambled), "{name}");
        }
    }
}

/// The 24 words of the secret that a backend derives from `seed`.
fn secret_words(backend: &str, seed: u64) -> Vec<u64> {
    let name = format!("gen_secret_{backend}");
    let Val::Array(bytes) = value_of(&name, &[Val::u64(seed)]) else { panic!("{name}") };
    let bytes: Vec<u8> = bytes
        .iter()
        .map(|b| match b {
            Val::Scalar(sv) if sv.width == IntWidth::I8 && !sv.signed => sv.bits as u8,
            other => panic!("{name} returned {other:?}"),
        })
        .collect();
    assert_eq!(bytes.len(), 192);
    bytes.as_chunks().0.iter().map(|word| u64::from_le_bytes(*word)).collect()
}

#[test]
fn derived_secrets_match_the_reference_in_every_backend() {
    let default = secret_words("generic", 0);
    assert_eq!(default[0], 0xbe4b_a423_396c_feb8);
    for seed in [0, 1, 0x9e37_79b1_85eb_ca8d, u64::MAX] {
        let want: Vec<u64> = (default.iter().enumerate())
            .map(|(i, word)| match i % 2 {
                0 => word.wrapping_add(seed),
                _ => word.wrapping_sub(seed),
            })
            .collect();
        for backend in ["generic", "avx2", "avx512"] {
            assert_eq!(secret_words(backend, seed), want, "{backend}, seed {seed:#x}");
        }
    }
}

/// `mix32` takes and returns a pair of words, which the capture lowers to a
/// struct, and passes a subslice to a callee.
#[test]
fn mix32_updates_a_struct_state() {
    let fold = |x: u64, y: u64| {
        let product = u128::from(x) * u128::from(y);
        product as u64 ^ (product >> 64) as u64
    };
    let [a0, a1, b0, b1, ..] = words(3);
    let [s0, s1, s2, s3, lo, hi, seed, _] = words(77);
    let mix = |x0: u64, x1: u64, k0: u64, k1: u64| {
        fold(x0 ^ k0.wrapping_add(seed), x1 ^ k1.wrapping_sub(seed))
    };
    let want_lo = lo.wrapping_add(mix(a0, a1, s0, s1)) ^ b0.wrapping_add(b1);
    let want_hi = hi.wrapping_add(mix(b0, b1, s2, s3)) ^ a0.wrapping_add(a1);

    let pair = |lo, hi| Val::Tuple(vec![Val::u64(lo), Val::u64(hi)]);
    let mem = vec![
        alloc(1, 0, SHARED, &u64s(&[a0, a1])),
        alloc(2, 0, SHARED, &u64s(&[b0, b1])),
        alloc(3, 0, SHARED, &u64s(&[s0, s1, s2, s3])),
    ];
    let args = [pair(lo, hi), slice(1, 16), slice(2, 16), slice(3, 32), Val::u64(seed)];
    let (ret, after) = returned(run("mix32", SCALAR, &args, mem.clone()));
    assert_eq!((ret, after), (pair(want_lo, want_hi), mem));
}

/// `secret_window` returns a reference derived from its argument.
#[test]
fn secret_window_returns_an_interior_reference() {
    let mem = vec![alloc(1, 0, SHARED, &[5; 80])];
    for offset in [0, 1, 16] {
        let args = [slice(1, 80), usize_val(offset)];
        let (ret, after) = returned(run("secret_window", SCALAR, &args, mem.clone()));
        let want =
            PtrVal { alloc_id: Some(1), offset_bytes: offset as u64, width: IntWidth::Isize };
        assert_eq!((ret, after), (Val::Ptr(want), mem.clone()));
    }
}
