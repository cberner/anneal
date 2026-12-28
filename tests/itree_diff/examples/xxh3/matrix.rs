// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pin the inputs of the concrete xxh3 regression tests.
//!
//! Use https://github.com/cberner/xxh3 at
//! 0c09e3ec1a6072768dfe9a5f4064024b22ce2ed1. Its parent
//! 4123acc32593a33559c55ed2018a67277ceb3381 also works. For soft-float
//! only, apply the fix to a temporary copy of the parent and check the
//! resulting digest before capture.
//!
//! Set `ANNEAL_CAPTURE` to the built capture binary and `ANNEAL_SYSROOT` to
//! the pinned sysroot with the target libraries listed in the parent module.
//! Run `cargo run --locked -p anneal-itree-diff --example xxh3 -- CHECKOUT
//! --matrix DIR` with a fresh output directory. Set `XXH3_CAPTURES=DIR` for
//! `cargo test --release --manifest-path tools/anneal-mir-eval/Cargo.toml
//! --test xxh3_profile_v2 blocks::four_public_hashes -- --ignored`.
//!
//! For the two-entry checkout of the parent module the same command captures
//! the three x86 targets of `blocks::seeded_block_accumulators` instead.
//! Neither comparison runs the Lean proofs. For the four-entry build the
//! output also includes the checked soft-float capture and its structural
//! proof. With Anneal's trusted oleans on `LEAN_PATH`, run in DIR
//! `lean -o Captured.olean Captured.lean` then
//! `LEAN_PATH=".:$LEAN_PATH" lean Softfloat.lean`. This checks every body
//! for stubs and NEON instructions. It does not prove the hash results.

use anneal_itree_diff::rustc_runner::{build_child_path, join_dylib_path};

use super::*;

const TARGETS: [&str; 20] = [
    X86_64,
    AARCH64,
    X86_64_MUSL,
    X86_64_MSVC,
    RISCV64,
    X86_64_DARWIN,
    ANDROID,
    APPLE_ARM64,
    WINDOWS_ARM64,
    AARCH64_BE,
    AARCH64_SOFTFLOAT,
    ARMV7,
    S390X,
    POWERPC,
    THUMBV6M,
    WASM32,
    MSP430,
    I686,
    X32,
    ILP32,
];

pub(super) fn builds(target: &str) -> &'static [Build] {
    if detects_x86_features(target) {
        &[Build::Std, Build::Baseline, Build::Avx2, Build::Avx512f]
    } else if matches!(target, AARCH64_SOFTFLOAT | THUMBV6M | MSP430) {
        &[Build::Baseline]
    } else {
        &[Build::Std, Build::Baseline]
    }
}

/// Check the source-independent part of the replay even on workers
/// without an xxh3 checkout or cross-target standard libraries.
#[test]
fn four_entry_proof_roots() {
    let root = workspace_anneal_root().unwrap();
    let mut seen = HashSet::new();
    let mut count = 0;
    for target in TARGETS {
        assert!(seen.insert(target), "{target}");
        let dir = tempfile::tempdir().unwrap();
        let modules = proof_modules(&root, dir.path(), Mode::FourHash, target);
        let includes = |name| modules.iter().any(|m| m.name == name);
        assert!(includes("Result.Short"), "{target}");
        match target {
            X86_64 | X86_64_MUSL | X86_64_MSVC | X86_64_DARWIN | I686 | X32 => {
                assert!(includes("Result.FourX86"), "{target}");
                assert_eq!(builds(target).len(), 4);
            }
            AARCH64 | ANDROID | APPLE_ARM64 | WINDOWS_ARM64 | ILP32 => {
                assert!(includes("Result.FourArm"), "{target}");
                assert_eq!(builds(target).len(), 2);
            }
            _ => assert!(includes("Result.FourGeneric"), "{target}"),
        }
        assert_eq!(includes("Result.X86Twins"), target == X86_64);
        assert_eq!(includes("Result.ArmTwins"), target == AARCH64);
        for &build in builds(target) {
            assert_eq!(four_entry_fingerprint(target, build).len(), 64);
            count += 1;
        }
    }
    assert_eq!(count, 49);
}

/// Apply the upstream cfg change to the pinned input in memory.
/// Preserve the indentation of guards on expressions as well as items.
fn softfloat_source(source: &str) -> String {
    let guard = r#"#[cfg(all(target_arch = "aarch64", target_endian = "little"))]"#;
    let mut result = String::new();
    let mut first = true;
    for line in source.lines() {
        if first && line == guard {
            result.push_str(
                "// The soft-float ABI is incompatible with NEON even in unreachable functions.\n",
            );
            first = false;
        }
        result.push_str(line);
        result.push('\n');
        if let Some(indent) = line.strip_suffix(guard) {
            result.push_str(indent);
            result.push_str("#[cfg(not(target_abi = \"softfloat\"))]\n");
        }
    }
    assert_eq!(format!("{:x}", Sha256::digest(&result)), SOFTFLOAT_SOURCE);
    result
}

/// Copy only the two authenticated inputs into the capture directory.
pub(super) fn stage(checkout: &Path, dir: &Path, target: &str, four: bool) {
    let src = checkout.join("src");
    let lib = pinned(&src.join("lib.rs"), if four { LIB } else { SEEDED_LIB });
    fs::write(dir.join("lib.rs"), lib).unwrap();
    let source = fs::read_to_string(src.join("xxh3.rs")).unwrap();
    let digest = format!("{:x}", Sha256::digest(&source));
    let file = dir.join("xxh3.rs");
    if four {
        assert!(
            matches!(digest.as_str(), SOURCE | SOFTFLOAT_SOURCE),
            "unexpected xxh3.rs {digest}"
        );
        if target == AARCH64_SOFTFLOAT && digest == SOURCE {
            eprintln!("Applying the soft-float cfg change in the temporary checkout for {target}");
            fs::write(file, softfloat_source(&source)).unwrap();
            return;
        }
    } else {
        assert_eq!(digest, SEEDED_SOURCE);
    }
    fs::write(file, source).unwrap();
}

pub(super) fn four_entries(checkout: &Path) -> bool {
    let lib = fs::read(checkout.join("src/lib.rs")).unwrap();
    format!("{:x}", Sha256::digest(lib)) == LIB
}

pub(super) fn capture_all(checkout: &Path, output: &Path) {
    let tool = |key: &str| fs::canonicalize(env::var_os(key).expect(key)).unwrap();
    let capture = tool("ANNEAL_CAPTURE");
    let sysroot = tool("ANNEAL_SYSROOT");
    let child_path = build_child_path(&sysroot.join("bin")).unwrap();
    let libs = join_dylib_path(&sysroot.join("lib"));
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path().canonicalize().unwrap();
    let four = four_entries(checkout);
    let targets: &[&str] = if four { &TARGETS } else { &[X86_64, I686, X32] };
    fs::create_dir(output).unwrap();
    for &target in targets {
        stage(checkout, &dir, target, four);
        let root = dir.join("lib.rs");
        for &build in builds(target) {
            let label = match build {
                Build::Std => "std",
                Build::Baseline => "baseline",
                Build::Avx2 => "avx2",
                Build::Avx512f => "avx512f",
            };
            let name = format!("{target}-{label}");
            let out = dir.join(&name);
            let inv = build_capture_invocation_with_env(
                &capture,
                &root,
                "xxh3",
                target,
                &out,
                &sysroot,
                &libs,
                &child_path,
                &[],
                Some(&dir),
                |k| env::var_os(k),
            )
            .arg("--source-file")
            .arg(dir.join("xxh3.rs"))
            .arg("--scope")
            .arg("crate")
            .arg("--shard-min-bodies")
            .arg("128");
            run(&configure(inv, build, target), &dir);
            let expected = if four {
                four_entry_fingerprint(target, build)
            } else {
                fingerprint(Mode::Hash, build, target)
            };
            let lean = pinned(&out.join("Captured.lean"), expected);
            if four && let Some(other) = twin(Mode::FourHash, target) {
                check_only_target_differs(
                    Mode::FourHash,
                    build,
                    target,
                    other,
                    std::str::from_utf8(&lean).unwrap(),
                );
            }
            if target == AARCH64_SOFTFLOAT {
                fs::write(output.join("Captured.lean"), lean).unwrap();
                fs::write(
                    output.join("Softfloat.lean"),
                    include_str!("../../tests/xxh3/Softfloat.lean.in"),
                )
                .unwrap();
            }
            fs::copy(out.join("capture.json"), output.join(format!("{name}.json"))).unwrap();
            eprintln!("Checked {name}");
        }
    }
}

const SOURCE: &str = "7e622d3fc3332c67bd4d684733ca00ba567f80cc4099b1582be920e9f38bdd32";
const LIB: &str = "cc0f918b26e9a2470edad53c5aa1f033631a54114e2ed6293c9760b4f5d5d461";
const SOFTFLOAT_SOURCE: &str = "258749dfd20519e42354467696d836a296e23ca10c9ca264113185fb01efc891";

/// SHA-256 of the whole-crate Lean module, including the target, panic
/// strategy, compile-time features and every captured body.
#[rustfmt::skip]
pub(super) fn four_entry_fingerprint(target: &str, build: Build) -> &'static str {
    match (target, build) {
        (X86_64, Build::Std) => "3baab3e5920864d7c9a72649a92e80fa1e0f9b5f0c355b7fdbab91e8961e9046",
        (X86_64, Build::Baseline) => "7a65ccd99a93fca48e3162755f45c52da9756d846928f909df83389266b628bd",
        (X86_64, Build::Avx2) => "37145cce3a5c6f3764fe6f9d4a588d44cd5ffe3659b88f69f8546c812d831ee2",
        (X86_64, Build::Avx512f) => "2027d5987d0172534fbf296c4fc01979140eac23606719ec07ab96bcb0b04afb",
        (X86_64_MUSL, Build::Std) => "102b2c44bc2813089f3ae67093906e04dd50aa1586a8daf290b78b950ef40175",
        (X86_64_MUSL, Build::Baseline) => "aec676e484034c52b5fac27ad5a3bb41ce55a0e1fbd42fb46fa386130c88c37a",
        (X86_64_MUSL, Build::Avx2) => "505b1995630b3cd6d08f12aecb63bde605ac0f9e0c0593ae2d121a6403bab14f",
        (X86_64_MUSL, Build::Avx512f) => "229f5a4911a00841dc5828912019f4f2c87b0d78190beb9d78b71bd593f035ab",
        (X86_64_MSVC, Build::Std) => "a6f03644f686127a9bdfd24bb9d831f4698acb30f867ed616bccbd5e5e17aab5",
        (X86_64_MSVC, Build::Baseline) => "db41e18bc325c04501ec8cae592c6cdeeac093e32f36ba2849d41c531284bcd9",
        (X86_64_MSVC, Build::Avx2) => "ccac79bd1a8656dec373fbeede3f29fde8324cb6a2689c30e3b187773ebef7b5",
        (X86_64_MSVC, Build::Avx512f) => "0e7f5e9300468f3ee26fb16fe2bf61f9607f961e49111996d617b6ab74e6c8a7",
        (RISCV64, Build::Std) => "98a505813b73bf1b7d83ce00d27fffe8e07aaf79b1b1ca052c9afb4622df8344",
        (RISCV64, Build::Baseline) => "98a505813b73bf1b7d83ce00d27fffe8e07aaf79b1b1ca052c9afb4622df8344",
        (X86_64_DARWIN, Build::Std) => "c5a81f55d5c05da936fb445d62870e27e2da262de5e7378fd4d7fed442c3fcde",
        (X86_64_DARWIN, Build::Baseline) => "5a1213497d78c7d16d54b311b6657ec535f06b2683636014d45328b6f5ffffa6",
        (X86_64_DARWIN, Build::Avx2) => "10742ba91bbca08584520eae676c0cd78735d58dc06fee28b47c5351623c55b9",
        (X86_64_DARWIN, Build::Avx512f) => "4ec75657169fb6315eb9934d968a9f0cccfe69de5d6bc8b615e6e99fe677b16f",
        (AARCH64_BE, Build::Std) => "02a9a7d6f42d2449a9c0243bb75b879e6a89277a081b2b39ca4758925266f1eb",
        (AARCH64_BE, Build::Baseline) => "02a9a7d6f42d2449a9c0243bb75b879e6a89277a081b2b39ca4758925266f1eb",
        (AARCH64_SOFTFLOAT, Build::Baseline) => "a70163407a9948aa2010f3ef2ea9c185f07b5d8aea790c283f00a6789646b2ea",
        (ARMV7, Build::Std) => "4e08670f9f6a850786299e5d611e3342cf3ce87bf9a303f9b178d188316319bd",
        (ARMV7, Build::Baseline) => "4e08670f9f6a850786299e5d611e3342cf3ce87bf9a303f9b178d188316319bd",
        (S390X, Build::Std) => "8d269b57e47af0c7b7e54befdf595f03935e93ed1666fcf7da7299ad70f67c32",
        (S390X, Build::Baseline) => "8d269b57e47af0c7b7e54befdf595f03935e93ed1666fcf7da7299ad70f67c32",
        (POWERPC, Build::Std) => "744506c87ca535007b5f4ba7057769123503028ba8d4f7a99b6791e5b45deda9",
        (POWERPC, Build::Baseline) => "744506c87ca535007b5f4ba7057769123503028ba8d4f7a99b6791e5b45deda9",
        (THUMBV6M, Build::Baseline) => "2f58a9e48147274205c38c5acc70f490bb5cc284149526f9cba4fdd241d802f3",
        (WASM32, Build::Std) => "41f4150a5e4c406b6a1a7a1c2188e8587ed51c3c6ab90e7b5d15ccd2c1723774",
        (WASM32, Build::Baseline) => "41f4150a5e4c406b6a1a7a1c2188e8587ed51c3c6ab90e7b5d15ccd2c1723774",
        (MSP430, Build::Baseline) => "1133c9b625ecdfbd6b62b29414c9c36d75cf031082daa06e15a9bea1be16f156",
        (I686, Build::Std) => "8cb1844450ee6247ae1d27c0498d19656192c0c2a2459c2f0fcb71fc8366ac76",
        (I686, Build::Baseline) => "a8cefe82c6701b7792ca918c1869d5b39bf090881b710e6b04ee5b14213d6c19",
        (I686, Build::Avx2) => "e992e96b6465df5f65d98a1ed7da895ccfcc5692803ed21e7c340d6ab6969e97",
        (I686, Build::Avx512f) => "06b405a399b745a192fdc614cfca3304466691b1bb8fe6afad48313fda992522",
        (X32, Build::Std) => "6aa2e001086c66a4eb5dd09c631345c64dc5c90d0c6e97918a83641b296cd26e",
        (X32, Build::Baseline) => "16b2694b4766df737e4433579e3af2691d5e83ba118423b18c0737ca2dba869d",
        (X32, Build::Avx2) => "b7456a0e3444d8773886a75dad1b503a76bf5b3382dccd1fe03056f4acd468fa",
        (X32, Build::Avx512f) => "9cce84433ea1e7bec50c02d31ad35459f4b568e54e7b5b37449d2d19d73da200",
        (AARCH64, Build::Std) => "b7cdfe9799e4adab4fedbc77cde61914478ba1e24c2756222ca043531921c920",
        (AARCH64, Build::Baseline) => "aba6b02bde7ff239837f28309508d64dbf892a029e48b5603a9b6650edbcac60",
        (ANDROID, Build::Std) => "a2ba8128eef68c3191e6dd127ef5d3a0966242a525b6ebefd4c4939fc8faea80",
        (ANDROID, Build::Baseline) => "1c39312de35cb909ad994eb01140c2991f08eb88df68dcbd4956bec9b49f4b3b",
        (APPLE_ARM64, Build::Std) => "4b49e93591b6aa723905403d28ac41ec47f1a47343c70e093c03b5dc95ad1593",
        (APPLE_ARM64, Build::Baseline) => "f295fb6337949829c91a65a48b1a8f8cebce00fc9dd8fc28560307e430fda623",
        (WINDOWS_ARM64, Build::Std) => "a5ea7a5bf81f159537465c75dc70c5c7a58f01bc326368a27fe08d2d3c2933a1",
        (WINDOWS_ARM64, Build::Baseline) => "a2f87bb73de29c1d52fc6a2147addee610897d4b23897e4cfdd87b35bfc94dcc",
        (ILP32, Build::Std) => "842bcbff9566e7572b7f0951dfca5835784d7f806de724d9b9641aa2f8dc0e27",
        (ILP32, Build::Baseline) => "d39fedaa5d811651d825d73f2f810e303441c1489b400995123f97807cc9a079",
        _ => panic!("unexpected build for {target}"),
    }
}
