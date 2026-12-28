// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Regression checks on fresh whole-crate captures. Run the xxh3 example
//! with `--matrix DIR`, then set `XXH3_CAPTURES=DIR` for the ignored test.
//! The older fixtures predate the block accumulators.

use super::*;

const SEED: u64 = 0x9e37_79b1_85eb_ca8d;

// XXH3_64bits_withSeed and XXH3_128bits_withSeed from xxHash 0.8.2 for
// byte i = (31*i + 7) mod 256. The first pair uses seed zero, the second
// uses SEED. A 257-byte input has four complete stripes before the tail.
#[rustfmt::skip]
const ANSWERS: &[(usize, u64, u128, u64, u128)] = &[
    (0,
     0x2d06800538d394c2, 0x99aa06d3014798d8_6001c324468d497f,
     0xa8a6b918b2f0364a, 0x00feaa732a3ce25e_a986dfc5d7605bfe,
    ),
    (1,
     0x4c5cca45d0f4811f, 0x495b62073ef70ca4_4c5cca45d0f4811f,
     0xfb9ffac0328029fc, 0x9fa6e8d542998318_fb9ffac0328029fc,
    ),
    (16,
     0x7e484c18d74895d0, 0x650fe308c566747d_f853dd94614dfa07,
     0x26c2d15b7487bbca, 0x4038ac93e1fbefb9_7d4c6808183281e4,
    ),
    (17,
     0x208bde5ee2bed407, 0x18217300b5132d5a_78c349fe81b2f26c,
     0xe23bcf5579fba1ad, 0xf2a8e20a8a439f4e_20e2c38ca80ab467,
    ),
    (32,
     0x03df0ac5255d1446, 0x3220ff5fe507b3c0_5726e079716c6a62,
     0x807ad75cc06e6f3d, 0xeaeb9c29684869d7_a74df3cb30564c08,
    ),
    (33,
     0x199a362122d71f46, 0x91a4c56ad1b91d88_3b25275300c8b44e,
     0x49b5560ad4cdee9c, 0x9c573909dbde5c92_755ce18434f2a606,
    ),
    (64,
     0xdd30702ab46b3745, 0xf9bfa77da0891a96_36c5f7e547426bc4,
     0xaf32af1e62007ce1, 0x8aa294bd24acaa63_166680184b66420e,
    ),
    (65,
     0xfab36b851b94ce20, 0x5642c5d38e6e787d_d0d1d7884590a330,
     0xb42103fc01c75b16, 0x5249e600505958f7_f02d7c3478f6b3a3,
    ),
    (96,
     0xd245cd2541582982, 0x59861d1adb3e51a2_63451be079edd707,
     0x8226999d3624ddb4, 0x89b250d64bb8bbaf_774f3473ccdc6fc0,
    ),
    (97,
     0x60e3e1d0d43785b3, 0x0912f66857975b13_fa4138b7dc44e45b,
     0xbf7b3b98b097fc27, 0xfaab310d738606dd_607bce1c74eab589,
    ),
    (128,
     0xf92b70eaa21a6288, 0xb4f87b99d2db8a51_1e04fad9f0cacb4d,
     0xb1c90c5fd3057802, 0xb93177b1add76d49_fb764597092f4de3,
    ),
    (129,
     0xf8f76713f2bb60fa, 0x6881633650cd8924_c51bc887976aef63,
     0x990e67f9fdc90324, 0x77411d75aa9fe792_5bb32961f5c73d2b,
    ),
    (239,
     0xcaa9b7a588464745, 0x75acb2ecd970b399_6df5c761356a5057,
     0x477f4ebf224feed6, 0x6596e75fd5288dbb_e854d858bc1278c5,
    ),
    (240,
     0xccc7375172c41f03, 0xde57aab31e77a2ff_93e173833f75ab66,
     0x2444e7e48efc6ac6, 0x6ec718b6397e48b4_b9446eac5e73fe21,
    ),
    (241,
     0x0b3b630948ce4a00, 0x92b991a7192f3f08_0b3b630948ce4a00,
     0xf07787ac704f3881, 0xcd7b0050cb17ea6c_f07787ac704f3881,
    ),
    (257,
     0x12ef0ff633841459, 0x0f849a4f3e33b6c2_12ef0ff633841459,
     0x382dff5ef8e55cef, 0x9d63c337dce6e332_382dff5ef8e55cef,
    ),
    (511,
     0x0fec8fb6eae1df8b, 0xf7b19289ed756843_0fec8fb6eae1df8b,
     0x9d2e86a2bed5b221, 0x5cfef5cd3b5a27d6_9d2e86a2bed5b221,
    ),
    (512,
     0xefc2e52d1c2ffbaa, 0x2080c7d36a7ea4bb_efc2e52d1c2ffbaa,
     0x2c671204fb200b09, 0xcb9cb628785e70a9_2c671204fb200b09,
    ),
    (513,
     0xeb39b64b9df98485, 0x5743258caa8d9322_eb39b64b9df98485,
     0x4f2d7d2e2a2dda8d, 0xbda8a4fb57c29d98_4f2d7d2e2a2dda8d,
    ),
    (1023,
     0xf0d330ce2b3300fb, 0x8e8ed756aa1f01fa_f0d330ce2b3300fb,
     0xeb3ba8d886bd5994, 0xbf822eaca127f2b9_eb3ba8d886bd5994,
    ),
    (1024,
     0x23bc880ebf0d29c6, 0x4c17271c906df792_23bc880ebf0d29c6,
     0x24c0c97d8287aa1c, 0xfa5972c3beafce60_24c0c97d8287aa1c,
    ),
    (1025,
     0xc09fdfbc398c7d82, 0x70a4eb1b9691d77f_c09fdfbc398c7d82,
     0x2140326eb68d6f18, 0x44e0308dcd629355_2140326eb68d6f18,
    ),
];

// Inspect the trace as well as the digest. The x86 unseeded entry points
// choose between two separate functions at 512 bytes. On little-endian
// hard-float AArch64 each entry point has its own block function.
fn check_dispatch(
    program: &Program,
    detected: Detected,
    name: &str,
    len: usize,
    entered: impl Fn(&str) -> bool,
) {
    let width = name.trim_end_matches("_with_seed");
    if len <= 240 {
        assert!(entered(&format!("{width}_0to240")));
        return;
    }
    let unseeded = width == name;
    let suffix = if unseeded { "_unseeded" } else { "" };
    let target = program.target.name();
    let backend = match detected {
        AVX512 | BOTH => "avx512",
        AVX2 => "avx2",
        SCALAR if target.starts_with("aarch64-") && !target.ends_with("softfloat") => "neon",
        SCALAR => "generic",
    };
    let large = format!("{width}_large_{backend}{suffix}");
    assert!(entered(&large), "missing {large} for {target} at {len}");
    if backend == "neon" {
        assert!(entered(&format!("accumulate_block_neon_{width}{suffix}")));
    } else if unseeded && detected != SCALAR {
        assert_eq!(entered(&format!("{large}_blocks")), len > 512);
        assert_eq!(entered(&format!("{large}_stripes")), len <= 512);
    }
}

fn check(program: &Program, detected: Detected, unseeded: bool) {
    let wide = |x| Val::Scalar(ScalarVal::new(IntWidth::I128, false, x));
    for &(len, zero64, zero128, hash64, hash128) in ANSWERS {
        let bytes: Vec<_> = (0..len).map(|i| (31 * i + 7) as u8).collect();
        let mem = vec![alloc(1, 0, SHARED, &bytes)];
        let run_hash = |name: &str, seed: Option<u64>, want: Val| {
            let mut args = vec![slice(1, len)];
            args.extend(seed.map(Val::u64));
            let mut cfg = config(program, detected);
            cfg.record_events = true;
            let caller = CallerMemory { allocations: mem.clone() };
            let id = body_id_in(program, name);
            let trace = eval_body_with_caller_mem(program, id, &args, caller, 200_000, &cfg);
            let (ret, after) = returned(trace.outcome);
            check_dispatch(program, detected, name, len, |body| {
                let path = format!("rust-path-v1::xxh3::{body}");
                trace.events.iter().any(|ev| program.bodies[ev.def_id].identity == path)
            });
            assert_eq!(ret, want, "{name}({len} bytes, {seed:?}) with {detected:?}");
            assert_eq!(after, mem, "{name} changed caller memory");
        };
        if unseeded {
            run_hash("hash64", None, Val::u64(zero64));
            run_hash("hash128", None, wide(zero128));
        }
        run_hash("hash64_with_seed", Some(0), Val::u64(zero64));
        run_hash("hash128_with_seed", Some(0), wide(zero128));
        run_hash("hash64_with_seed", Some(SEED), Val::u64(hash64));
        run_hash("hash128_with_seed", Some(SEED), wide(hash128));
    }
}

fn check_matrix(unseeded: bool) {
    let root = PathBuf::from(env::var_os("XXH3_CAPTURES").expect("set XXH3_CAPTURES"));
    let mut builds = BTreeSet::new();
    let mut targets = BTreeSet::new();
    for file in fs::read_dir(root).unwrap() {
        let path = file.unwrap().path();
        if path.extension().is_none_or(|ext| ext != "json") {
            continue;
        }
        let json = fs::read_to_string(&path).unwrap();
        let program = CaptureInput::from_json_str(&json).unwrap().into_program();
        let target = program.target.name();
        let build = path.file_stem().unwrap().to_str().unwrap().strip_prefix(target).unwrap();
        assert!(matches!(program.scope, anneal_mir_eval::Scope::Crate));
        let feature = match build {
            "-avx2" => Some(X86Requirement::Avx2),
            "-avx512f" => Some(X86Requirement::Avx512f),
            _ => None,
        };
        assert_eq!(program.target_feature, feature);
        assert!(program.bodies.iter().all(|b| !b.is_external));
        assert!(builds.insert((target, build.to_owned())));
        targets.insert(target);
        let x86 = target.starts_with("x86") || target.starts_with("i686");
        let cases = match build {
            "-std" if x86 => &[SCALAR, AVX2, AVX512, BOTH][..],
            "-std" | "-baseline" => &[SCALAR][..],
            "-avx2" => &[AVX2][..],
            "-avx512f" => &[AVX512][..],
            _ => panic!("unexpected build {build}"),
        };
        for &detected in cases {
            eprintln!("{target}{build} {detected:?}");
            check(&program, detected, unseeded);
        }
    }
    assert_eq!((targets.len(), builds.len()), if unseeded { (20, 49) } else { (3, 12) });
}

#[test]
#[ignore = "needs the four-entry xxh3 matrix in XXH3_CAPTURES"]
fn four_public_hashes() {
    check_matrix(true);
}

#[test]
#[ignore = "needs the 673e605d x86 matrix in XXH3_CAPTURES"]
fn seeded_block_accumulators() {
    check_matrix(false);
}
