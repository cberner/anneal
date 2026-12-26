// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Both public hash widths against known answers, for each detector setting.

use super::*;

/// `PRIME64_1` of the algorithm, used as a seed.
const PRIME64: u64 = 0x9e37_79b1_85eb_ca8d;

/// Digests that the captured crate computes natively:
/// `(length, seed, hash64_with_seed, hash128_with_seed)`, over the bytes of
/// [`native_input`]. The lengths are the ends of the short-input classes, one
/// block and one byte more, and two blocks with a remainder.
const NATIVE: &[(usize, u64, u64, u128)] = &[
    (0, 0, 0x2d06800538d394c2, 0x99aa06d3014798d8_6001c324468d497f),
    (0, PRIME64, 0xa8a6b918b2f0364a, 0x00feaa732a3ce25e_a986dfc5d7605bfe),
    (1, 0, 0xc44bdff4074eecdb, 0xa6cd5e9392000f6a_c44bdff4074eecdb),
    (1, PRIME64, 0x032be332dd766ef8, 0x20e49abcc53b3842_032be332dd766ef8),
    (3, 0, 0xe14090f554a5ea90, 0x977fcbc0448b49f6_e14090f554a5ea90),
    (3, PRIME64, 0x072c000d5cfe809f, 0xa7263802b7d703c5_072c000d5cfe809f),
    (4, 0, 0x2e8d078a566e9749, 0x4e82b36688c5328f_4ee6926f0426173e),
    (4, PRIME64, 0xc78fc70884112819, 0x47a13b3cf1b82b2d_70630e5888b5ccdc),
    (8, 0, 0xcd1c7f88482fcaef, 0x7b4966a681f18d57_79d85adaeefd615e),
    (8, PRIME64, 0x9520070aa2040b1a, 0x63fff60a6c755d92_463909432b28706a),
    (9, 0, 0xbfe43def699fa9e3, 0x200d098a7113e15f_ee5940d4df4715ae),
    (9, PRIME64, 0x7f17f269596b1a97, 0x605cc98c4e74956d_fefb4fb03e25f899),
    (16, 0, 0x81e9eb8634460bb9, 0x78e8ab538d3acaab_37286a19cf622308),
    (16, PRIME64, 0xd7b6171d7f2e801e, 0xb3d85d0cdafb6a7b_f5753e9a6e631943),
    (17, 0, 0x9998430fd0a655be, 0x1ea709ada2b9c32e_33bed349ec1c0ce7),
    (17, PRIME64, 0x2645c71c33424f39, 0x27c1cac6a19b66bd_c96ae6415a980126),
    (128, 0, 0x75eca5c5d5594884, 0x5ac741c59c95d36a_e1f0636051ccd2be),
    (128, PRIME64, 0x04f7af0e8418ce34, 0x50fa44e674ceb312_054925cb9daa1f7a),
    (129, 0, 0xa05da42e7a4e4667, 0x1240f4d960139642_cfb3fed667226458),
    (129, PRIME64, 0xfa404b1cfb446afc, 0x218306135924ff4c_69f15a40d8bd17f0),
    (240, 0, 0x5eb2467c8c9e3969, 0x640a6149838a7599_b2e6947c477a4ab0),
    (240, PRIME64, 0xee3c616df5bb8fe1, 0xc30d2b0f4065734e_752ff291dc4021c1),
    (241, 0, 0x2d431e984c441f15, 0xe817e20e53e42a8c_2d431e984c441f15),
    (241, PRIME64, 0x81aadbeff92a6c78, 0x0522d4b6ae996eb4_81aadbeff92a6c78),
    (1024, 0, 0xe99def1145f12936, 0xdf4c8b9ff9715101_e99def1145f12936),
    (1024, PRIME64, 0xcb6920288f6922a8, 0x164d219b3391f153_cb6920288f6922a8),
    (1025, 0, 0x83cba9b371e4e7f4, 0x63e845aab7eb695f_83cba9b371e4e7f4),
    (1025, PRIME64, 0xa9876e3fb1823c61, 0xd31bc3202b983658_a9876e3fb1823c61),
    (2113, 0, 0x6a4f8bea40f2ab7d, 0x7ecf9bf36bd7b71b_6a4f8bea40f2ab7d),
    (2113, PRIME64, 0x439c28622f468a89, 0x7a6eadd57b488f4b_439c28622f468a89),
];

/// Digests that commit `73c81b90a5d42c6e48c1c26b75ac4bdf1fe1113f`, the parent
/// of the fix, computes on a big-endian machine, where it selected its NEON
/// functions: `(length, seed, hash64_with_seed, hash128_with_seed)` over the
/// bytes of [`native_input`]. Miri ran them for `aarch64_be-unknown-linux-gnu`.
/// Only the inputs of at most 240 bytes agree with [`NATIVE`].
const BIG_ENDIAN_NEON: &[(usize, u64, u64, u128)] = &[
    (240, 0, 0x5eb2467c8c9e3969, 0x640a6149838a7599_b2e6947c477a4ab0),
    (240, PRIME64, 0xee3c616df5bb8fe1, 0xc30d2b0f4065734e_752ff291dc4021c1),
    (241, 0, 0x6c1d9af5379dd434, 0xd8face0138a9d176_6c1d9af5379dd434),
    (241, PRIME64, 0x08dee9ec83a9776e, 0x9c53ae5b3584916d_08dee9ec83a9776e),
    (1024, 0, 0x4eee2787bb7e0109, 0xad6dc4a0b79c96d3_4eee2787bb7e0109),
    (1024, PRIME64, 0x7856e83bc38eb077, 0x46544fc300fdb07e_7856e83bc38eb077),
    (1025, 0, 0x313560d233dfab88, 0x151e88f62999d7ae_313560d233dfab88),
    (1025, PRIME64, 0x17c938ebee8300ec, 0x7cf1cd28f1b74396_17c938ebee8300ec),
];

/// Seeds of the xxHash sanity test.
const SANITY_PRIME32: u64 = 2_654_435_761;
const SANITY_PRIME64: u64 = 11_400_714_785_074_694_797;

/// Entries `(length, seed, digest)` of the `XSUM_XXH3` and `XSUM_XXH128` tables
/// of xxHash's [`xsum_sanity_check.c`], which `theory/Anneal/XXH3/Vectors.lean`
/// also checks. They do not depend on the captured crate.
///
/// [`xsum_sanity_check.c`]: https://github.com/Cyan4973/xxHash/blob/35b0373c697b5f160d3db26b1cbb45a0d5ba788c/cli/xsum_sanity_check.c
const SANITY64: &[(usize, u64, u64)] = &[
    (0, SANITY_PRIME64, 0xa8a6_b918_b2f0_364a),
    (1, SANITY_PRIME64, 0x032b_e332_dd76_6ef8),
    (6, 0, 0x27b5_6a84_cd2d_7325),
    (12, SANITY_PRIME64, 0xe730_3e1b_2336_de0e),
    (24, 0, 0xa3fe_70bf_9d35_10eb),
    (80, SANITY_PRIME64, 0xc6dd_0cb6_9953_2e73),
    (195, 0, 0xcd94_217e_e362_ec3a),
    (403, SANITY_PRIME64, 0x6259_f6ec_fd64_43fd),
    (2048, 0, 0xdd59_e2c3_a5f0_38e0),
    (2367, SANITY_PRIME64, 0xd2db_3415_b942_b42a),
];
const SANITY128: &[(usize, u64, u128)] = &[
    (0, SANITY_PRIME32, 0x9222_0ae5_5e14_ab50_5444_f786_9c67_1ab0),
    (1, 0, 0xa6cd_5e93_9200_0f6a_c44b_dff4_074e_ecdb),
    (6, SANITY_PRIME32, 0x5a86_5b53_89ab_d2b1_269d_8f70_be98_856e),
    (12, 0, 0x6e3e_fd8f_c780_2b18_061a_1927_13f6_9ad9),
    (24, SANITY_PRIME32, 0x3162_0267_14a6_a243_d730_4c54_ebad_40a9),
    (81, 0, 0x4952_f581_81ab_0042_5e8b_afb9_f95f_b803),
    (222, SANITY_PRIME32, 0x9182_0016_621e_97f1_ae99_5bb8_af91_7a8d),
    (403, SANITY_PRIME64, 0xbed3_1197_1e0b_e8f2_6259_f6ec_fd64_43fd),
    (2048, 0, 0xf736_557f_d470_73a5_dd59_e2c3_a5f0_38e0),
];

/// Input bytes of [`NATIVE`].
fn native_input(len: usize) -> Vec<u8> {
    (0..len as u32).map(|i| (i.wrapping_mul(2_654_435_761) >> 24) as u8).collect()
}

/// Input bytes of the sanity tables (`XSUM_fillTestBuffer`).
fn sanity_input(len: usize) -> Vec<u8> {
    let mut state = SANITY_PRIME32;
    (0..len)
        .map(|_| {
            let byte = (state >> 56) as u8;
            state = state.wrapping_mul(SANITY_PRIME64);
            byte
        })
        .collect()
}

/// Hash `input` in memory that carries neither alignment nor mutability, and
/// check that the memory comes back as it was.
fn hash(program: &Program, name: &str, detected: Detected, input: &[u8], seed: u64) -> Val {
    let mem = vec![alloc(1, 0, SHARED, input)];
    let args = [slice(1, input.len()), Val::u64(seed)];
    let (digest, after) = returned(run_in(program, name, detected, &args, mem.clone()));
    assert_eq!(after, mem, "{name} changed its input of {} bytes", input.len());
    digest
}

fn u128_val(value: u128) -> Val {
    Val::Scalar(ScalarVal::new(IntWidth::I128, false, value))
}

/// Check every known answer of both public hashes in `program`.
pub fn check_all(program: &Program, detected: Detected) {
    for &(len, seed, want64, want128) in NATIVE {
        let input = native_input(len);
        let got = hash(program, "hash64_with_seed", detected, &input, seed);
        assert_eq!(got, Val::u64(want64), "hash64 of {len} bytes, seed {seed:#x}");
        let got = hash(program, "hash128_with_seed", detected, &input, seed);
        assert_eq!(got, u128_val(want128), "hash128 of {len} bytes, seed {seed:#x}");
    }
    for &(len, seed, want) in SANITY64 {
        let got = hash(program, "hash64_with_seed", detected, &sanity_input(len), seed);
        assert_eq!(got, Val::u64(want), "sanity hash64 of {len} bytes, seed {seed:#x}");
    }
    for &(len, seed, want) in SANITY128 {
        let got = hash(program, "hash128_with_seed", detected, &sanity_input(len), seed);
        assert_eq!(got, u128_val(want), "sanity hash128 of {len} bytes, seed {seed:#x}");
    }
}

/// Check the known answers for inputs that start at an odd offset in an aligned
/// allocation, between other bytes. The offsets 1, 3, 5 and 7 take turns, and
/// each length has the same one with and without a seed.
pub fn check_unaligned(program: &Program, detected: Detected) {
    for (i, &(len, seed, want64, want128)) in NATIVE.iter().enumerate() {
        let offset = 1 + i / 2 % 4 * 2;
        let bytes = [&vec![0xa5; offset], &native_input(len)[..], &[0x5a; 9]].concat();
        let mem = vec![alloc(1, 4, SHARED, &bytes)];
        let mut input = slice(1, len);
        let Val::SlicePtr { ptr, .. } = &mut input else { unreachable!() };
        ptr.offset_bytes = offset as u64;
        let args = [input, Val::u64(seed)];
        for (name, want) in
            [("hash64_with_seed", Val::u64(want64)), ("hash128_with_seed", u128_val(want128))]
        {
            let (digest, after) = returned(run_in(program, name, detected, &args, mem.clone()));
            assert_eq!(digest, want, "{name} of {len} bytes at {offset}, seed {seed:#x}");
            assert_eq!(after, mem, "{name} changed its input of {len} bytes");
        }
    }
}

/// Check that `program` computes the digests of [`BIG_ENDIAN_NEON`], and that
/// those are wrong exactly for the inputs of more than 240 bytes.
pub fn check_big_endian_neon(program: &Program) {
    for &(len, seed, digest64, digest128) in BIG_ENDIAN_NEON {
        let input = native_input(len);
        let got = hash(program, "hash64_with_seed", SCALAR, &input, seed);
        assert_eq!(got, Val::u64(digest64), "hash64 of {len} bytes, seed {seed:#x}");
        let got = hash(program, "hash128_with_seed", SCALAR, &input, seed);
        assert_eq!(got, u128_val(digest128), "hash128 of {len} bytes, seed {seed:#x}");

        let want = NATIVE.iter().find(|row| (row.0, row.1) == (len, seed)).unwrap();
        let (want64, want128) = (want.2, want.3);
        assert_eq!(digest64 == want64, len <= 240, "hash64 of {len} bytes, seed {seed:#x}");
        assert_eq!(digest128 == want128, len <= 240, "hash128 of {len} bytes, seed {seed:#x}");
    }
}

#[test]
fn public_hashes_match_known_answers_without_wide_features() {
    check_all(program(), SCALAR);
}

#[test]
fn public_hashes_match_known_answers_with_avx2() {
    check_all(program(), AVX2);
}

#[test]
fn public_hashes_match_known_answers_with_avx512f() {
    check_all(program(), AVX512);
}

/// Bodies of `program` that one public hash of `len` bytes enters.
pub fn entered(program: &Program, name: &str, detected: Detected, len: usize) -> BTreeSet<String> {
    let mut config = config(program, detected);
    config.record_events = true;
    let mem = CallerMemory { allocations: vec![alloc(1, 0, SHARED, &native_input(len))] };
    let args = [slice(1, len), Val::u64(0)];
    let id = body_id_in(program, name);
    let trace = eval_body_with_caller_mem(program, id, &args, mem, 200_000, &config);
    let expected: Vec<X86Requirement> =
        [(detected.0, X86Requirement::Avx2), (detected.1, X86Requirement::Avx512f)]
            .into_iter()
            .filter_map(|(on, feature)| on.then_some(feature))
            .collect();
    assert_eq!(trace.x86_features, expected);
    returned(trace.outcome);
    let bodies = &program.bodies;
    trace.events.iter().map(|event| bodies[event.def_id].identity.clone()).collect()
}

/// The digest does not reveal which backend ran, so check the bodies entered.
#[test]
fn detector_answers_select_the_backend_of_long_inputs() {
    for width in ["hash64", "hash128"] {
        let public = format!("{width}_with_seed");
        for (detected, backend) in
            [(SCALAR, "generic"), (AVX2, "avx2"), (AVX512, "avx512"), (BOTH, "avx512")]
        {
            let bodies = entered(program(), &public, detected, 1025);
            for candidate in ["generic", "avx2", "avx512"] {
                for kernel in [
                    format!("{width}_large_{candidate}"),
                    format!("accumulate_stripe_{candidate}"),
                    format!("scramble_accumulators_{candidate}"),
                ] {
                    assert_eq!(
                        bodies.contains(&format!("rust-path-v1::xxh3::{kernel}")),
                        candidate == backend,
                        "{kernel} for {detected:?}"
                    );
                }
            }
        }
        // Short inputs never ask the detector.
        let short = |detected| entered(program(), &public, detected, 240);
        assert_eq!(short(BOTH), short(SCALAR));
    }
}
