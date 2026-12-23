// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Capture for each admitted target, on an x86-64 host.

use std::process::Output;

use serde_json::json;

use super::common::*;

const X86_64: &str = "x86_64-unknown-linux-gnu";
const AARCH64: &str = "aarch64-unknown-linux-gnu";
const ARMV7: &str = "armv7-unknown-linux-gnueabihf";
const THUMBV6M: &str = "thumbv6m-none-eabi";
const WASM32: &str = "wasm32-unknown-unknown";
const MSP430: &str = "msp430-none-elf";
/// Each other x86_64 target, its `CaptureTarget`, and a cfg that holds only
/// there.
const OTHER_X86_64: &[(&str, &str, &str)] = &[(
    "x86_64-unknown-linux-musl",
    "x86_64UnknownLinuxMusl",
    r#"all(target_env = "musl", target_feature = "crt-static")"#,
)];

/// Capture `source` in crate scope for `target` and return the result.
fn capture_for(target: &str, source: &str, extra: &[&str]) -> (Capture, Output) {
    let fixture = Capture::new(source.as_bytes());
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"))
        .current_dir(fixture.directory.path())
        .args(["capture", "--crate-name=session", "--scope=crate", "--crate-root"])
        .arg(&fixture.source)
        .arg("--source-file")
        .arg(&fixture.source)
        .arg("--target")
        .arg(target)
        .arg("--out-dir")
        .arg(&fixture.output)
        .arg("--sysroot")
        .arg(sysroot())
        .args(extra)
        .output()
        .unwrap();
    (fixture, output)
}

fn captured_for(target: &str, source: &str) -> Capture {
    let (fixture, output) = capture_for(target, source, &[]);
    assert!(output.status.success(), "{target}: {} {}", stdout(&output), stderr(&output));
    assert_eq!(fixture.manifest()["configuration"]["target"], target);
    fixture
}

#[test]
fn each_target_captures_its_own_cfg_and_names_itself_in_lean() {
    // `std` and `no_std` crates load different target libraries.
    for attrs in ["", "#![no_std]"] {
        let source = format!(
            r#"{attrs}
            #[cfg(target_arch = "x86_64")]
            pub fn native() -> u64 {{ 8664 }}
            #[cfg(target_arch = "aarch64")]
            pub fn native() -> u64 {{ 6464 }}
            pub fn load(bytes: &[u8; 8]) -> u64 {{ u64::from_le_bytes(*bytes) ^ native() }}
            pub fn wide(x: usize) -> u128 {{ (x as u128) << usize::BITS }}
            "#
        );
        let x86 = captured_for(X86_64, &source);
        let arm = captured_for(AARCH64, &source);
        let field = |ctor| format!("    target := Trusted.MirAst.CaptureTarget.{ctor}\n  }}");
        let (x86_lean, arm_lean) = (x86.lean_source(), arm.lean_source());
        assert!(x86_lean.contains(&field("x86_64UnknownLinuxGnu")), "{x86_lean}");
        assert!(arm_lean.contains(&field("aarch64UnknownLinuxGnu")), "{arm_lean}");
        // The two captures differ in the selected constant and the target and
        // in nothing else.
        assert_eq!(
            x86_lean
                .replace("x86_64UnknownLinuxGnu", "aarch64UnknownLinuxGnu")
                .replace("(BitVec.ofNat 128 8664)", "(BitVec.ofNat 128 6464)"),
            arm_lean,
        );
        assert_ne!(x86_lean, arm_lean);
        if attrs.is_empty() {
            compile_captured_lean_if_trusted_sources_present(&arm.output.join("Captured.lean"));
        }
    }
}

/// The x86_64 targets differ in their platform cfgs but not in their layout, in
/// how they detect CPU features, or in what a feature requires.
#[test]
fn x86_64_targets_capture_the_same_program_except_for_their_cfgs() {
    for &(target, ctor, cfg) in OTHER_X86_64 {
        let source = format!(
            r#"
            #[cfg({cfg})]
            pub fn native() -> u64 {{ 7001 }}
            #[cfg(not({cfg}))]
            pub fn native() -> u64 {{ 7000 }}
            #[repr(C)]
            pub struct Mixed {{ small: u8, wide: u128, word: usize }}
            pub fn swap(x: &Mixed) -> Mixed {{
                Mixed {{ small: x.small, wide: x.word as u128, word: x.wide as usize }}
            }}
            #[target_feature(enable = "avx2")]
            fn wide(x: u64) -> u64 {{ x ^ native() }}
            pub fn dispatch(x: u64) -> u64 {{
                if std::is_x86_feature_detected!("avx512f") {{
                    0
                }} else if std::is_x86_feature_detected!("avx2") {{
                    unsafe {{ wide(x) }}
                }} else {{
                    x
                }}
            }}
            "#
        );
        let gnu = captured_for(X86_64, &source);
        let other = captured_for(target, &source);
        assert!(gnu.lean_source().contains("CoreCallOp.x86Detect true"), "{target}");
        assert_eq!(
            gnu.lean_source()
                .replace("x86_64UnknownLinuxGnu", ctor)
                .replace("(BitVec.ofNat 128 7000)", "(BitVec.ofNat 128 7001)"),
            other.lean_source(),
        );
        compile_captured_lean_if_trusted_sources_present(&other.output.join("Captured.lean"));

        // A further feature is recorded in the same way.
        let avx2 = |target| {
            let (fixture, output) =
                capture_for(target, "pub fn selected() {}", &["--target-feature", "avx2"]);
            assert!(output.status.success(), "{target}: {} {}", stdout(&output), stderr(&output));
            fixture.lean_source()
        };
        assert_eq!(avx2(X86_64).replace("x86_64UnknownLinuxGnu", ctor), avx2(target));
    }
}

/// With 32-bit pointers, `usize`, references and everything that holds them
/// shrink. `u64` keeps its alignment on Arm, and `u128` has that of `u64`.
#[test]
fn armv7_captures_the_layouts_of_32_bit_pointers() {
    let source = r#"
        pub struct Mixed { pub small: u8, pub wide: u128, pub word: usize, pub long: u64 }
        pub fn swap(x: &Mixed) -> Mixed {
            Mixed { small: x.small, wide: x.long as u128, word: x.word, long: x.wide as u64 }
        }
        pub struct Held { pub v: Option<Vec<u32>>, pub b: Option<Box<[u8]>>, pub n: u8 }
        pub fn lens(h: &Held) -> usize {
            let v = match &h.v { Some(v) => v.len(), None => 0 };
            let b = match &h.b { Some(b) => b.len(), None => 0 };
            v ^ b ^ h.n as usize
        }
        pub fn width() -> usize { size_of::<&[u8]>() + usize::BITS as usize }
        pub fn sum(a: &[u64], b: &[u64], c: &[u8]) -> u64 {
            let mut out = 0u64;
            for (i, x) in a.iter().enumerate() { out ^= *x ^ i as u64; }
            for (x, y) in a.iter().zip(b.iter()) { out ^= *x ^ *y; }
            for x in c.chunks_exact(8) { out ^= x[0] as u64; }
            for i in (0..=3usize).rev() { out ^= i as u64; }
            out
        }
    "#;
    let arm = captured_for(ARMV7, source);
    let lean = arm.lean_source();
    for part in [
        "public import Trusted.MirSemantics.Boundary\n",
        "\nattribute [instance] Trusted.MirAst.arm32Layout\n",
        "    pointerWidthBits := 32,\n",
        "    target := Trusted.MirAst.CaptureTarget.armv7UnknownLinuxGnueabihf\n  }",
        // Size, alignment as a power of two, and field offsets.
        " 32 3 [28, 0, 24, 16])",
        // Three words for a `Vec` and two for a boxed slice. Capture compares
        // their order and the value of `None` with those of rustc.
        " 24 2 [0, 12, 20])",
        // `Enumerate`, `Zip` and `ChunksExact` of slices, and the reversed
        // `RangeInclusive`.
        " 12 2 [0, 8])",
        " 24 2 [0, 8])",
        " 20 2 [0, 8, 12])",
        " 12 2 [0, 4, 8])",
        // The size of a wide pointer plus the bits of a `usize`.
        "Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 8)",
        "Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 32)",
    ] {
        assert!(lean.contains(part), "{part}: {lean}");
    }
    compile_captured_lean_if_trusted_sources_present(&arm.output.join("Captured.lean"));

    let x86 = captured_for(X86_64, source).lean_source();
    assert!(!x86.contains("arm32Layout") && !x86.contains("MirSemantics"), "{x86}");
    assert!(x86.contains("    pointerWidthBits := 64,\n"), "{x86}");
}

/// A fieldless enum has the alignment that the target gives its tag, and
/// `repr(align)` can raise it. armv7 aligns `u128` to 8 bytes and x86_64 to 16.
#[test]
fn fieldless_enums_are_captured_with_the_alignment_of_the_target() {
    let tag = "(Trusted.MirAst.MirTy.enum {";
    let raised = "    size := 16,\n    alignLog2 := 4,\n";
    for (target, repr, part) in [
        (ARMV7, "u128", tag),
        (ARMV7, "u128, align(16)", raised),
        (X86_64, "u128", tag),
        // `u128` already has this alignment.
        (X86_64, "u128, align(16)", tag),
    ] {
        let source = format!(
            "#[repr({repr})] pub enum E {{ A = 1, B = 2 }}\n\
             pub fn align(x: &E) -> usize {{ align_of_val(x) }}"
        );
        let fixture = captured_for(target, &source);
        let lean = fixture.lean_source();
        assert!(lean.contains(part), "{target}, {repr}: {lean}");
        assert_eq!(lean.contains(tag), part == tag, "{target}, {repr}: {lean}");
        compile_captured_lean_if_trusted_sources_present(&fixture.output.join("Captured.lean"));
    }
}

/// The profiles that model 64-bit pointers only refuse the narrower targets.
#[test]
fn narrow_targets_have_no_tree_borrows_or_concurrent_capture() {
    for target in [ARMV7, THUMBV6M, WASM32, MSP430] {
        for flag in ["--experimental-tree-borrows", "--concurrent"] {
            let (fixture, output) = capture_for(target, "pub fn selected() {}", &[flag]);
            assert_refused(flag, &fixture, &output, &format!("{flag} does not support {target}"));
            assert_eq!(status(&output)["status"], "unsupported");
        }
    }
}

/// thumbv6m has the layout of armv7. A crate without std is the same program on
/// both, apart from its cfgs and the target. A crate with std does not compile
/// there.
#[test]
fn thumbv6m_captures_a_crate_without_std() {
    let source = r#"#![no_std]
        #[cfg(target_os = "none")]
        pub fn native() -> u64 { 6000 }
        #[cfg(not(target_os = "none"))]
        pub fn native() -> u64 { 7000 }
        pub fn word(bytes: &[u8], at: usize) -> u64 {
            u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap()) ^ native()
        }
        pub fn store(words: &mut [u64; 8], at: usize, x: u64) { words[at] ^= x; }
    "#;
    let captured = |target| {
        let (fixture, output) = capture_for(target, source, &["--panic", "abort"]);
        assert!(output.status.success(), "{target}: {} {}", stdout(&output), stderr(&output));
        fixture
    };
    let (thumb, arm) = (captured(THUMBV6M), captured(ARMV7));
    assert_eq!(
        thumb
            .lean_source()
            .replace("thumbv6mNoneEabi", "armv7UnknownLinuxGnueabihf")
            .replace("(BitVec.ofNat 128 6000)", "(BitVec.ofNat 128 7000)"),
        arm.lean_source(),
    );
    compile_captured_lean_if_trusted_sources_present(&thumb.output.join("Captured.lean"));

    let (fixture, output) = capture_for(THUMBV6M, "pub fn selected() {}", &[]);
    assert_eq!(status(&output)["status"], "compiler_failed", "{output:?}");
    assert!(stderr(&output).contains("can't find crate for `std`"), "{}", stderr(&output));
    fixture.assert_no_capture_artifacts();
}

/// wasm32 aligns `u128` to 16 bytes and armv7 to 8. Otherwise their layouts
/// agree. The target has std, and capture works with and without it.
#[test]
fn wasm32_captures_its_own_alignment_of_u128() {
    let source = r#"
        #[repr(C)]
        pub struct Pair { pub first: u64, pub second: u128 }
        pub fn flip(x: &Pair) -> Pair {
            Pair { first: x.second as u64, second: x.first as u128 }
        }
        pub fn word(bytes: &[u8], at: usize) -> u64 {
            u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap())
        }
        pub fn width() -> usize { size_of::<&[u8]>() + usize::BITS as usize }
    "#;
    for source in [source.to_owned(), format!("#![no_std]{source}")] {
        let captured = |target, layout: &str| {
            let (fixture, output) = capture_for(target, &source, &["--panic", "abort"]);
            assert!(output.status.success(), "{target}: {} {}", stdout(&output), stderr(&output));
            let lean = fixture.lean_source();
            for part in ["    pointerWidthBits := 32,\n", layout] {
                assert!(lean.contains(part), "{target}: {part}: {lean}");
            }
            (fixture, lean.replace(layout, ""))
        };
        // Size, alignment as a power of two, and field offsets.
        let (wasm, lean) = captured(WASM32, " 32 4 [0, 16])");
        let (_arm, other) = captured(ARMV7, " 24 3 [0, 8])");
        assert_eq!(
            lean.replace("wasm32UnknownUnknown", "armv7UnknownLinuxGnueabihf")
                .replace("ilp32Layout", "arm32Layout"),
            other
        );
        compile_captured_lean_if_trusted_sources_present(&wasm.output.join("Captured.lean"));
    }
}

/// The pinned toolchain has no library for msp430, not even `core`. Capture
/// admits the target and says what is missing. The header of the replay runner
/// `tests/itree_diff/examples/xxh3.rs` tells how to build `core`.
#[test]
fn msp430_needs_a_core_that_the_toolchain_does_not_have() {
    let (fixture, output) =
        capture_for(MSP430, "#![no_std] pub fn selected() {}", &["--panic", "abort"]);
    let missing = "no standard library for target msp430-none-elf";
    assert_refused(MSP430, &fixture, &output, missing);
}

#[test]
fn unmodeled_targets_are_refused_before_the_compiler_runs() {
    for target in [
        "aarch64-unknown-linux-musl",
        "aarch64-apple-darwin",
        "aarch64_be-unknown-linux-gnu",
        "i686-unknown-linux-gnu",
        "",
    ] {
        // The compiler would report the syntax error.
        let (fixture, output) = capture_for(target, "pub fn {", &[]);
        assert_refused(target, &fixture, &output, "unsupported target");
        assert_eq!(status(&output)["status"], "unsupported");
    }
}

/// Builtin cfgs. rustc denies each on the command line for every target, even
/// where it sets the same cfg itself.
const FORGED: [&str; 15] = [
    r#"target_arch="aarch64""#,
    r#"target_arch="x86_64""#,
    r#"target_os="none""#,
    r#"target_env="musl""#,
    r#"target_endian="big""#,
    r#"target_pointer_width="32""#,
    r#"target_vendor="apple""#,
    r#"target_abi="eabi""#,
    r#"target_family="wasm""#,
    r#"target_has_atomic="128""#,
    r#"target_feature="avx512f""#,
    r#"target_feature="neon""#,
    r#"target_feature="crt-static""#,
    "target_has_reliable_f128_math",
    "windows",
];

fn cfg_arguments(cfgs: &[&'static str]) -> Vec<&'static str> {
    cfgs.iter().flat_map(|cfg| ["--cfg", *cfg]).collect()
}

#[test]
fn rustc_denies_a_forged_builtin_cfg() {
    for target in [X86_64, AARCH64] {
        let (fixture, output) =
            capture_for(target, "pub fn selected() {}", &cfg_arguments(&FORGED));
        assert_eq!(output.status.code(), Some(1), "{target}: {output:?}");
        assert_eq!(status(&output)["status"], "compiler_failed", "{target}: {output:?}");
        for cfg in FORGED {
            let error = format!("error: unexpected `--cfg {cfg}` flag");
            assert!(stderr(&output).contains(&error), "{target} {cfg}: {}", stderr(&output));
        }
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn a_crate_that_allows_forged_builtin_cfgs_is_refused() {
    // Without the lint, an x86-64 capture could hold the AArch64 body.
    let source = |attribute: &str| {
        format!(
            r#"{attribute}
            #[cfg(target_arch = "aarch64")]
            pub fn native() -> u64 {{ 6464 }}
            #[cfg(not(target_arch = "aarch64"))]
            pub fn native() -> u64 {{ 8664 }}
            "#
        )
    };
    for target in [X86_64, AARCH64] {
        for (level, cfgs) in [("allow", &FORGED[..1]), ("allow", &FORGED[1..]), ("warn", &[])] {
            let source = source(&format!("#![{level}(explicit_builtin_cfgs_in_flags)]"));
            let (fixture, output) = capture_for(target, &source, &cfg_arguments(cfgs));
            let expected = format!("lint `explicit_builtin_cfgs_in_flags` is at level `{level}`");
            assert_refused(&format!("{target} {cfgs:?}"), &fixture, &output, &expected);
            assert_eq!(status(&output)["status"], "unsupported");
        }
        captured_for(target, &source("#![forbid(explicit_builtin_cfgs_in_flags)]"));
    }
}

#[test]
fn platform_cfgs_that_the_lint_skips_are_refused() {
    for (target, name, cfg) in [
        (X86_64, "unix", r#"unix="x""#),
        (X86_64, "target_arch", "target_arch"),
        (AARCH64, "windows", r#"windows="x""#),
        (AARCH64, "target_family", "target_family"),
    ] {
        let (fixture, output) = capture_for(target, "pub fn selected() {}", &["--cfg", cfg]);
        let expected = format!("disagrees with the specification of {target}");
        assert_refused(cfg, &fixture, &output, &expected);
        assert!(stdout(&output).contains(&format!("cfg({name})")), "{output:?}");
    }
}

#[test]
fn atomics_are_captured_only_for_x86_64() {
    // `AtomicU128` exists only on `aarch64`.
    let wide = r#"
        #![feature(integer_atomics)]
        use core::sync::atomic::{AtomicU128, Ordering};
        pub fn selected(x: &AtomicU128) -> u128 { x.load(Ordering::SeqCst) }
    "#;
    let narrow = r#"
        use core::sync::atomic::{AtomicU64, Ordering};
        pub fn selected(x: &AtomicU64) -> u64 { x.load(Ordering::Relaxed) }
    "#;
    let allow = ["--allow-unstable-feature", "integer_atomics"];
    let concurrent = [&allow[..], &["--concurrent"]].concat();
    for source in [wide, narrow, "pub fn selected() {}"] {
        let (fixture, output) = capture_for(AARCH64, source, &concurrent);
        let expected = "--concurrent does not support aarch64-unknown-linux-gnu";
        assert_refused(source, &fixture, &output, expected);
        assert_eq!(status(&output)["status"], "unsupported");
    }
    for &(target, ..) in OTHER_X86_64 {
        let (fixture, output) = capture_for(target, narrow, &concurrent);
        let expected = format!("--concurrent does not support {target}");
        assert_refused(target, &fixture, &output, &expected);
        assert_eq!(status(&output)["status"], "unsupported");
    }
    for source in [wide, narrow] {
        let (fixture, output) = capture_for(AARCH64, source, &allow);
        assert_refused(source, &fixture, &output, "unsupported");
    }
    let (_, output) = capture_for(X86_64, narrow, &concurrent);
    assert!(output.status.success(), "{} {}", stdout(&output), stderr(&output));
    let (fixture, output) = capture_for(X86_64, wide, &concurrent);
    assert_eq!(status(&output)["status"], "compiler_failed", "{output:?}");
    fixture.assert_no_capture_artifacts();
}

const NEON_IMPORT: &str = "#![allow(unused)]\nuse core::arch::aarch64::*;\n";

#[test]
fn neon_intrinsics_capture_operations_and_immediates() {
    let fixture = captured_for(
        AARCH64,
        &format!(
            r#"{NEON_IMPORT}
            #[target_feature(enable = "neon")]
            pub fn registers(a: uint64x2_t, b: uint8x16_t, c: u32) -> uint64x2_t {{
                let bytes = vreinterpretq_u64_u8(veorq_u8(b, b));
                let (low, high) = (vmovn_u64(a), vshrn_n_u64::<32>(a));
                let sum = vmlal_u32(vmull_u32(low, vdup_n_u32(c)), high, low);
                let mixed = vextq_u64::<1>(sum, bytes);
                vaddq_u64(vshlq_n_u64::<63>(mixed), veorq_u64(vshrq_n_u64::<64>(a), bytes))
            }}
            // A caller needs no `target_feature` of its own.
            pub fn first_immediates(a: uint64x2_t) -> uint32x2_t {{
                unsafe {{
                    let b = vshlq_n_u64::<0>(vshrq_n_u64::<1>(a));
                    vshrn_n_u64::<1>(vextq_u64::<0>(a, b))
                }}
            }}
            pub fn load_bytes(src: &[u8; 16]) -> uint8x16_t {{
                unsafe {{ vld1q_u8(src.as_ptr()) }}
            }}
            pub fn load_words(src: &[u64; 2]) -> uint64x2_t {{
                unsafe {{ vld1q_u64(src.as_ptr()) }}
            }}
            pub fn store_words(dst: &mut [u64; 2], value: uint64x2_t) {{
                unsafe {{ vst1q_u64(dst.as_mut_ptr(), value) }}
            }}
            "#
        ),
    );
    let vector = |width: &str, lanes: u32, align_log2: u32| {
        json!({
            "kind": "simd",
            "elem": {"kind": "int", "width": width, "signed": false},
            "lanes": lanes,
            "align_log2": align_log2,
        })
    };
    let (u8x16, u64x2, u32x2) = (vector("i8", 16, 4), vector("i64", 2, 4), vector("i32", 2, 3));
    let elem = |width: &str| json!({"kind": "int", "width": width, "signed": false});
    let manifest = fixture.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    for (name, expected) in [
        (
            "registers",
            vec![
                json!({"kind": "simd_xor", "ty": u8x16}),
                json!({"kind": "neon_reinterpret_u64_u8"}),
                json!({"kind": "neon_movn_u64"}),
                json!({"kind": "neon_shrn_u64", "imm": 32}),
                json!({"kind": "simd_splat", "ty": u32x2}),
                json!({"kind": "neon_mull_u32"}),
                json!({"kind": "neon_mlal_u32"}),
                json!({"kind": "neon_ext_u64", "imm": 1}),
                json!({"kind": "neon_shl_u64", "imm": 63}),
                json!({"kind": "neon_shr_u64", "imm": 64}),
                json!({"kind": "simd_xor", "ty": u64x2}),
                json!({"kind": "simd_add", "ty": u64x2}),
            ],
        ),
        (
            "first_immediates",
            vec![
                json!({"kind": "neon_shr_u64", "imm": 1}),
                json!({"kind": "neon_shl_u64", "imm": 0}),
                json!({"kind": "neon_ext_u64", "imm": 0}),
                json!({"kind": "neon_shrn_u64", "imm": 1}),
            ],
        ),
        (
            "load_bytes",
            vec![
                json!({"kind": "slice_as_ptr", "elem": elem("i8")}),
                json!({"kind": "neon_ld1", "ty": u8x16}),
            ],
        ),
        (
            "load_words",
            vec![
                json!({"kind": "slice_as_ptr", "elem": elem("i64")}),
                json!({"kind": "neon_ld1", "ty": u64x2}),
            ],
        ),
        (
            "store_words",
            vec![
                json!({"kind": "slice_as_mut_ptr", "elem": elem("i64")}),
                json!({"kind": "neon_st1", "ty": u64x2}),
            ],
        ),
    ] {
        let suffix = format!("::{name}");
        let body = bodies.iter().find(|b| b["identity"].as_str().unwrap().ends_with(&suffix));
        let body = body.unwrap();
        assert!(body["target_feature"].is_null(), "{name}: {body}");
        let ops: Vec<_> = body["blocks"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(|block| block["terminator"].get("op"))
            .cloned()
            .collect();
        assert_eq!(ops, expected, "{name}");
    }
    compile_captured_lean_if_trusted_sources_present(&fixture.output.join("Captured.lean"));
}

/// The macro tests `cfg!(target_feature = "neon")` first, so the compiler
/// leaves the detector in a block that never runs.
#[test]
fn neon_detector_is_captured_as_dead_code() {
    let fixture = captured_for(
        AARCH64,
        r#"
        pub fn selected() -> bool { std::arch::is_aarch64_feature_detected!("neon") }
        pub fn after(other: bool) -> bool {
            other || std::arch::is_aarch64_feature_detected!("neon")
        }
        "#,
    );
    assert_eq!(fixture.lean_source().matches("CoreCallOp.neonDetect").count(), 2);
    compile_captured_lean_if_trusted_sources_present(&fixture.output.join("Captured.lean"));
}

#[test]
fn neon_outside_the_modeled_set_is_refused() {
    let features = "target-feature entry obligations are unsupported";
    let intrinsic = "unsupported NEON intrinsic or immediate";
    let detector = "unsupported CPU feature detector";
    let mixed = "body mixes reference and raw-pointer locals";
    for (source, expected) in [
        (r#"#[target_feature(enable = "sve")] pub fn selected(x: u64) -> u64 { x }"#, features),
        (r#"#[target_feature(enable = "fp16")] pub fn selected(x: u64) -> u64 { x }"#, features),
        (
            r#"#[target_feature(enable = "neon,sha3")] pub fn selected(x: u64) -> u64 { x }"#,
            features,
        ),
        (
            r#"pub fn selected() -> bool { std::arch::is_aarch64_feature_detected!("sve") }"#,
            detector,
        ),
        (
            r#"#[target_feature(enable = "neon")]
            pub fn selected(a: uint64x2_t) -> uint64x2_t { vsubq_u64(a, a) }"#,
            intrinsic,
        ),
        (
            "pub unsafe fn selected(dst: *mut u8, a: uint8x16_t) { unsafe { vst1q_u8(dst, a) } }",
            intrinsic,
        ),
        // A pointer from a reference is admitted only for the whole array.
        ("pub fn selected(a: &[u64; 4]) -> uint64x2_t { unsafe { vld1q_u64(a.as_ptr()) } }", mixed),
        ("pub fn selected(a: &[u8; 8]) -> uint8x16_t { unsafe { vld1q_u8(a.as_ptr()) } }", mixed),
    ] {
        let (fixture, output) = capture_for(AARCH64, &format!("{NEON_IMPORT}{source}"), &[]);
        assert_refused(source, &fixture, &output, expected);
        assert_eq!(status(&output)["status"], "unsupported", "{source}: {}", status(&output));
    }
    let source = format!(
        "{NEON_IMPORT}pub fn selected(a: uint64x2_t) -> uint32x2_t {{ unsafe {{ vmovn_u64(a) }} }}"
    );
    captured_for(AARCH64, &source);
    let (fixture, output) = capture_for(AARCH64, &source, &["--experimental-tree-borrows"]);
    assert_refused(&source, &fixture, &output, "is modeled only in the default profile");
    // The detector is modeled only there too.
    let detector =
        "pub fn selected() -> bool { std::arch::is_aarch64_feature_detected!(\"neon\") }";
    captured_for(AARCH64, detector);
    let (fixture, output) = capture_for(AARCH64, detector, &["--experimental-tree-borrows"]);
    assert_refused(detector, &fixture, &output, "unsupported CPU detection context");
    // No option turns the feature off.
    let (fixture, output) = capture_for(AARCH64, &source, &["--target-feature=-neon"]);
    assert_eq!(status(&output)["status"], "tool_failed", "{output:?}");
    fixture.assert_no_capture_artifacts();
}

#[test]
fn the_compiler_refuses_wrong_immediates_and_the_other_architecture() {
    let neon = |call: &str| {
        format!("{NEON_IMPORT}pub unsafe fn selected(a: uint64x2_t) {{ unsafe {{ {call}; }} }}")
    };
    // The intrinsics assert the range of their constant. An x86 detector,
    // feature, or vendor module does not exist on aarch64, and the reverse.
    for (target, source) in [
        (AARCH64, neon("vshrn_n_u64::<0>(a)")),
        (AARCH64, neon("vshrn_n_u64::<33>(a)")),
        (AARCH64, neon("vshrq_n_u64::<0>(a)")),
        (AARCH64, neon("vshrq_n_u64::<65>(a)")),
        (AARCH64, neon("vshlq_n_u64::<-1>(a)")),
        (AARCH64, neon("vshlq_n_u64::<64>(a)")),
        (AARCH64, neon("vextq_u64::<2>(a, a)")),
        (AARCH64, r#"pub fn selected() -> bool { std::is_x86_feature_detected!("avx2") }"#.into()),
        (
            AARCH64,
            r#"#[target_feature(enable = "avx2")] pub fn selected(x: u64) -> u64 { x }"#.into(),
        ),
        (AARCH64, "pub use core::arch::x86_64::__m128i;".into()),
        (X86_64, neon("vmovn_u64(a)")),
        (
            X86_64,
            r#"#[target_feature(enable = "neon")] pub fn selected(x: u64) -> u64 { x }"#.into(),
        ),
        (
            X86_64,
            r#"pub fn selected() -> bool { std::arch::is_aarch64_feature_detected!("neon") }"#
                .into(),
        ),
    ] {
        let (fixture, output) = capture_for(target, &source, &[]);
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        assert_eq!(status(&output)["status"], "compiler_failed", "{source}: {}", status(&output));
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn a_target_without_a_standard_library_in_the_sysroot_is_named() {
    let real = sysroot();
    let partial = tempfile::tempdir().unwrap();
    std::fs::create_dir_all(partial.path().join("lib/rustlib").join(X86_64).join("lib")).unwrap();
    std::os::unix::fs::symlink(real.join("bin"), partial.path().join("bin")).unwrap();
    let fixture = Capture::new(b"pub fn selected() {}");
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"))
        .args(["capture", "--crate-name=session", "--scope=crate", "--crate-root"])
        .arg(&fixture.source)
        .arg("--source-file")
        .arg(&fixture.source)
        .args(["--target", AARCH64, "--out-dir"])
        .arg(&fixture.output)
        .arg("--sysroot")
        .arg(partial.path())
        .output()
        .unwrap();
    assert_refused(
        "missing standard library",
        &fixture,
        &output,
        "no standard library for target aarch64-unknown-linux-gnu",
    );
}
