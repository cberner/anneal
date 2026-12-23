// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Capture for each admitted target, on an x86-64 host.

use std::{
    path::Path,
    process::{Command, Output},
};

use anneal_testkit::{no_std_sysroot, skips_without_std};
use serde_json::json;

use super::common::*;

const X86_64: &str = "x86_64-unknown-linux-gnu";
pub(crate) const AARCH64: &str = "aarch64-unknown-linux-gnu";
const RISCV64: &str = "riscv64gc-unknown-linux-gnu";
const SOFTFLOAT: &str = "aarch64-unknown-none-softfloat";
const ARMV7: &str = "armv7-unknown-linux-gnueabihf";
const S390X: &str = "s390x-unknown-linux-gnu";
const POWERPC: &str = "powerpc-unknown-linux-gnu";
const THUMBV6M: &str = "thumbv6m-none-eabi";
const WASM32: &str = "wasm32-unknown-unknown";
const MSP430: &str = "msp430-none-elf";
const I686: &str = "i686-unknown-linux-gnu";
const X32: &str = "x86_64-unknown-linux-gnux32";
const ILP32: &str = "aarch64-unknown-linux-gnu_ilp32";
/// Each other x86_64 target, its `CaptureTarget`, and a cfg that holds only
/// there.
const OTHER_X86_64: &[(&str, &str, &str)] = &[
    (
        "x86_64-unknown-linux-musl",
        "x86_64UnknownLinuxMusl",
        r#"all(target_env = "musl", target_feature = "crt-static")"#,
    ),
    (
        "x86_64-pc-windows-msvc",
        "x86_64PcWindowsMsvc",
        r#"all(windows, target_env = "msvc", target_feature = "sse3")"#,
    ),
    (
        "x86_64-apple-darwin",
        "x86_64AppleDarwin",
        r#"all(target_os = "macos", target_vendor = "apple", target_feature = "ssse3")"#,
    ),
];

/// Capture `source` in crate scope for `target` and return the result.
pub(crate) fn capture_for(target: &str, source: &str, extra: &[&str]) -> (Capture, Output) {
    capture_in(&sysroot(), target, source, extra)
}

/// [`capture_for`] for a `no_std` crate. If CI installs no library for
/// `target`, this uses a `core` that is compiled from source.
pub(crate) fn capture_with_core(target: &str, source: &str, extra: &[&str]) -> (Capture, Output) {
    capture_in(&no_std_sysroot(&sysroot(), target), target, source, extra)
}

fn capture_in(sysroot: &Path, target: &str, source: &str, extra: &[&str]) -> (Capture, Output) {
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
        .arg(sysroot)
        .args(extra)
        .output()
        .unwrap();
    (fixture, output)
}

pub(crate) fn captured_for(target: &str, source: &str) -> Capture {
    succeeded(target, capture_for(target, source, &[]))
}

/// [`captured_for`] with [`capture_with_core`].
pub(crate) fn captured_with_core(target: &str, source: &str, extra: &[&str]) -> Capture {
    succeeded(target, capture_with_core(target, source, extra))
}

fn succeeded(target: &str, (fixture, output): (Capture, Output)) -> Capture {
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
        } else {
            let soft = captured_for(SOFTFLOAT, &source).lean_source();
            assert!(soft.contains(&field("aarch64UnknownNoneSoftfloat")), "{soft}");
            assert_eq!(
                arm_lean.replace("aarch64UnknownLinuxGnu", "aarch64UnknownNoneSoftfloat"),
                soft
            );
        }
    }
}

/// The x86_64 targets differ in their platform cfgs but not in their layout, in
/// how they detect CPU features, or in what a feature requires. The macro that
/// detects a feature is in `std`. The crate that uses it is skipped for a
/// target whose library is not installed.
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
            pub fn wide(x: u64) -> u64 {{ x ^ native() }}
            "#
        );
        let assert_same_program = |gnu: Capture, other: Capture| {
            assert_eq!(
                gnu.lean_source()
                    .replace("x86_64UnknownLinuxGnu", ctor)
                    .replace("(BitVec.ofNat 128 7000)", "(BitVec.ofNat 128 7001)"),
                other.lean_source(),
            );
            compile_captured_lean_if_trusted_sources_present(&other.output.join("Captured.lean"));
        };
        let no_std = format!("#![no_std]{source}");
        let other = captured_with_core(target, &no_std, &[]);
        assert_same_program(captured_for(X86_64, &no_std), other);

        // A further feature is recorded in the same way.
        let avx2 = |target| {
            let selected = "#![no_std] pub fn selected() {}";
            captured_with_core(target, selected, &["--target-feature", "avx2"]).lean_source()
        };
        assert_eq!(avx2(X86_64).replace("x86_64UnknownLinuxGnu", ctor), avx2(target));

        if skips_without_std(&sysroot(), target, "a crate that detects CPU features") {
            continue;
        }
        let detects = format!(
            r#"{source}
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
        let gnu = captured_for(X86_64, &detects);
        assert!(gnu.lean_source().contains("CoreCallOp.x86Detect .avx512f false"), "{target}");
        assert_same_program(gnu, captured_for(target, &detects));
    }
}

/// Big-endian aarch64 captures the program of little-endian aarch64, with
/// constants in its own byte order. Lean learns the byte order of the machine
/// from an instance.
#[test]
fn aarch64_be_captures_its_byte_order() {
    let source = r#"#![no_std]
        const RAW: [u8; 4] = 0x0102_0304_u32.to_ne_bytes();
        pub fn raw() -> [u8; 4] { RAW }
        pub fn words() -> &'static [u16; 2] { &[0x0102, 0x0304] }
        #[repr(u16)]
        pub enum Direct { A(u16), B(u16) }
        const DIRECT: Direct = Direct::B(7);
        pub fn direct() -> Direct { DIRECT }
        pub enum Niche { A(char), B, C }
        const NICHE: Niche = Niche::C;
        pub fn niche() -> Niche { NICHE }
        pub fn native(x: u32) -> [u8; 4] { x.to_ne_bytes() }
        pub fn little(x: u32) -> [u8; 4] { x.to_le_bytes() }
        pub fn narrow(x: u64) -> bool { u16::try_from(x).is_ok() }
        pub fn big_endian() -> bool { cfg!(target_endian = "big") }
    "#;
    let bytes = |b: [u8; 4]| b.map(|b| format!("(Trusted.MirAst.RodataByte.init {b})")).join(", ");
    let flag = |b| format!("MirTy.bool (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 {b}))");
    let mut expected = captured_for(AARCH64, source).lean_source();
    let mut replace = |little: &str, big: &str| {
        assert_eq!(expected.matches(little).count(), 1, "{little}: {expected}");
        expected = expected.replace(little, big);
    };
    replace("aarch64UnknownLinuxGnu", "aarch64BeUnknownLinuxGnu");
    replace(
        "public import Trusted.MirAst\n",
        "public import Trusted.MirAst\npublic import Trusted.MirSemantics.Boundary\n",
    );
    replace(
        "\nnamespace Captured\n",
        "\nattribute [instance] Trusted.MirSemantics.bigEndian\n\nnamespace Captured\n",
    );
    replace(&bytes([4, 3, 2, 1]), &bytes([1, 2, 3, 4]));
    replace(&bytes([2, 1, 4, 3]), &bytes([1, 2, 3, 4]));
    replace(&bytes([1, 0, 7, 0]), &bytes([0, 1, 0, 7]));
    replace(&bytes([1, 0, 0x11, 0]), &bytes([0, 0x11, 0, 1]));
    replace(&flag(0), &flag(1));
    let big = captured_with_core("aarch64_be-unknown-linux-gnu", source, &[]);
    assert_eq!(big.lean_source(), expected);
}

/// RISC-V code is captured like that of x86_64. No CPU feature, detector or
/// intrinsic of the architecture is modeled.
#[test]
fn riscv64_captures_portable_code_only() {
    let source = r#"
        #[cfg(target_arch = "riscv64")]
        pub fn native() -> u64 { 6400 }
        #[cfg(not(target_arch = "riscv64"))]
        pub fn native() -> u64 { 8600 }
        #[repr(C)]
        pub struct Mixed { small: u8, wide: u128, word: usize }
        pub fn swap(x: &Mixed) -> Mixed {
            Mixed { small: x.small, wide: x.word as u128, word: x.wide as usize }
        }
        pub fn load(bytes: &[u8; 8]) -> u64 { u64::from_le_bytes(*bytes) ^ native() }
    "#;
    let (x86, riscv) = (captured_for(X86_64, source), captured_for(RISCV64, source));
    assert_eq!(
        x86.lean_source()
            .replace("x86_64UnknownLinuxGnu", "riscv64gcUnknownLinuxGnu")
            .replace("(BitVec.ofNat 128 8600)", "(BitVec.ofNat 128 6400)"),
        riscv.lean_source(),
    );
    compile_captured_lean_if_trusted_sources_present(&riscv.output.join("Captured.lean"));

    for (source, extra, expected) in [
        (
            r#"#[target_feature(enable = "zba")] pub fn selected(x: u64) -> u64 { x }"#,
            &[][..],
            "target-feature entry obligations are unsupported",
        ),
        (
            r#"pub fn selected() -> bool { std::arch::is_riscv_feature_detected!("zba") }"#,
            &[],
            "unsupported CPU feature detector",
        ),
        (
            "#![feature(riscv_ext_intrinsics)]\n\
             pub fn selected() { core::arch::riscv64::pause() }",
            &["--allow-unstable-feature", "riscv_ext_intrinsics"],
            "unsupported core/alloc call",
        ),
        (
            "pub fn selected() {}",
            &["--target-feature", "avx2"],
            "--target-feature requires an x86 target",
        ),
        (
            "pub fn selected() {}",
            &["--concurrent"],
            "--concurrent does not support riscv64gc-unknown-linux-gnu",
        ),
    ] {
        let (fixture, output) = capture_for(RISCV64, source, extra);
        assert_refused(source, &fixture, &output, expected);
        assert_eq!(status(&output)["status"], "unsupported", "{source}: {}", status(&output));
    }
}

/// Two answers about AVX-512F in one run can differ on macOS, so only a program
/// that asks at most once has the answers that Lean checks.
#[test]
fn a_macos_run_detects_avx512f_at_most_once() {
    let macos = "x86_64-apple-darwin";
    let windows = r#"
        pub fn wide() -> bool { std::is_x86_feature_detected!("avx512f") }
        pub fn selected(xs: &[usize]) -> bool { xs.windows(2).all(|_| wide()) }
    "#;
    let flags = ["--panic=abort"];
    succeeded(X86_64, capture_for(X86_64, windows, &flags));
    let (fixture, output) = capture_for(macos, windows, &flags);
    assert_refused(windows, &fixture, &output, "selected` can detect AVX-512F twice");
    let source = |body: &str| {
        format!(
            r#"
            pub fn wide() -> bool {{ std::is_x86_feature_detected!("avx512f") }}
            pub fn narrow() -> bool {{ std::is_x86_feature_detected!("avx2") }}
            pub fn selected(x: usize, f: fn() -> bool) -> bool {{ {body} }}
            "#
        )
    };
    for once in [
        "if x == 0 { wide() } else { std::is_x86_feature_detected!(\"avx512f\") }",
        "narrow() & wide() & narrow()",
        "f()",
    ] {
        captured_for(macos, &source(once));
    }
    for twice in [
        "std::is_x86_feature_detected!(\"avx512f\") & std::is_x86_feature_detected!(\"avx512f\")",
        "wide() & wide()",
        "let mut i = 0; while i < x { wide(); i += 1; } false",
        "f() & f()",
    ] {
        captured_for(X86_64, &source(twice));
        let (fixture, output) = capture_for(macos, &source(twice), &[]);
        assert_refused(twice, &fixture, &output, "selected` can detect AVX-512F twice");
        assert_eq!(status(&output)["status"], "unsupported");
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
        const WIDTHS: usize = 1000 * size_of::<&[u8]>() + usize::BITS as usize;
        pub fn widths() -> usize { WIDTHS }
        pub fn sum(a: &[u64], b: &[u64], c: &[u8]) -> u64 {
            let mut out = 0u64;
            for (i, x) in a.iter().enumerate() { out ^= *x ^ i as u64; }
            for (x, y) in a.iter().zip(b.iter()) { out ^= *x ^ *y; }
            for x in c.chunks_exact(8) { out ^= x[0] as u64; }
            for (i, x) in c.chunks_exact(8).enumerate() { out ^= x[0] as u64 ^ i as u64; }
            for i in (0..=3usize).rev() { out ^= i as u64; }
            out
        }
        pub fn groups(d: &[[usize; 2]]) -> usize {
            let (groups, rest) = d.as_chunks::<3>();
            groups.len() ^ rest.len()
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
        // `Enumerate`, `Zip` and `ChunksExact` of slices, `Enumerate` of
        // `ChunksExact`, and the reversed `RangeInclusive`.
        " 12 2 [0, 8])",
        " 24 2 [0, 8])",
        " 20 2 [0, 8, 12])",
        " 24 2 [0, 8, 12])",
        " 12 2 [0, 4, 8])",
        "Trusted.MirAst.CoreCallOp.sliceAsChunks ",
        // The size of a wide pointer and the bits of a `usize`, as one number
        // that occurs nowhere else.
        "Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 8032)",
    ] {
        assert_eq!(lean.matches(part).count(), 1, "{part}: {lean}");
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
/// both, apart from its cfgs and the target. A crate that needs std, which the
/// target does not have, is a compile error and leaves no output.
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
    let captured = |target| captured_with_core(target, source, &["--panic", "abort"]);
    let (thumb, arm) = (captured(THUMBV6M), captured(ARMV7));
    assert_eq!(
        thumb
            .lean_source()
            .replace("thumbv6mNoneEabi", "armv7UnknownLinuxGnueabihf")
            .replace("(BitVec.ofNat 128 6000)", "(BitVec.ofNat 128 7000)"),
        arm.lean_source(),
    );
    compile_captured_lean_if_trusted_sources_present(&thumb.output.join("Captured.lean"));

    let (fixture, output) = capture_with_core(THUMBV6M, "pub fn selected() {}", &[]);
    assert_eq!(status(&output)["status"], "compiler_failed", "{output:?}");
    assert!(stderr(&output).contains("can't find crate for `std`"), "{}", stderr(&output));
    fixture.assert_no_capture_artifacts();
}

/// wasm32 aligns `u128` to 16 bytes and armv7 to 8. Otherwise their layouts
/// agree. The target has std, and capture works with and without it. The crate
/// with std is skipped where the library of the target is not installed.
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
    for std in [false, true] {
        if std && skips_without_std(&sysroot(), WASM32, "the crate with std") {
            continue;
        }
        let source = if std { source.to_owned() } else { format!("#![no_std]{source}") };
        let captured = |target, layout: &str| {
            let capture = if std { capture_for } else { capture_with_core };
            let fixture = succeeded(target, capture(target, &source, &["--panic", "abort"]));
            let lean = fixture.lean_source();
            for part in ["    pointerWidthBits := 32,\n", layout] {
                assert_eq!(lean.matches(part).count(), 1, "{target}: {part}: {lean}");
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

/// With 16-bit pointers, a reference to a slice has 4 bytes. msp430 aligns no
/// scalar type to more than 2 bytes.
#[test]
fn msp430_captures_the_layouts_of_16_bit_pointers() {
    let source = r#"#![no_std]
        pub struct Mixed { pub small: u8, pub wide: u128, pub word: usize, pub long: u64 }
        pub fn swap(x: &Mixed) -> Mixed {
            Mixed { small: x.small, wide: x.long as u128, word: x.word, long: x.wide as u64 }
        }
        const WIDTHS: usize = 1000 * size_of::<&[u8]>() + usize::BITS as usize;
        pub fn widths() -> usize { WIDTHS }
        pub fn sum(a: &[u64], b: &[u64]) -> u64 {
            let mut out = 0u64;
            for (i, x) in a.iter().enumerate() { out ^= *x ^ i as u64; }
            for (x, y) in a.iter().zip(b.iter()) { out ^= *x ^ *y; }
            for (i, x) in a.chunks_exact(4).enumerate() { out ^= x[0] ^ i as u64; }
            for i in (0..=3usize).rev() { out ^= i as u64; }
            out
        }
        pub fn groups(d: &[[usize; 2]]) -> usize {
            let (groups, rest) = d.as_chunks::<3>();
            groups.len() ^ rest.len()
        }
    "#;
    let fixture = captured_with_core(MSP430, source, &["--panic", "abort"]);
    let lean = fixture.lean_source();
    for part in [
        "\nattribute [instance] Trusted.MirAst.msp430Layout\n",
        "    pointerWidthBits := 16,\n",
        "    target := Trusted.MirAst.CaptureTarget.msp430NoneElf\n  }",
        // Size, alignment as a power of two, and field offsets.
        " 28 1 [26, 0, 24, 16])",
        // `Enumerate` and `Zip` of slices, `Enumerate` of `ChunksExact`, and
        // the reversed `RangeInclusive`.
        " 6 1 [0, 4])",
        " 12 1 [0, 4])",
        " 12 1 [0, 4, 6])",
        " 6 1 [0, 2, 4])",
        "Trusted.MirAst.CoreCallOp.sliceAsChunks ",
        // The size of a wide pointer and the bits of a `usize`, as one number
        // that occurs nowhere else.
        "Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 4016)",
    ] {
        assert_eq!(lean.matches(part).count(), 1, "{part}: {lean}");
    }
    compile_captured_lean_if_trusted_sources_present(&fixture.output.join("Captured.lean"));
}

#[test]
fn unmodeled_targets_are_refused_before_the_compiler_runs() {
    for target in [
        "aarch64-unknown-linux-musl",
        "aarch64-apple-ios",
        "aarch64_be-unknown-linux-musl",
        "i586-unknown-linux-gnu",
        "arm64ec-pc-windows-msvc",
        "aarch64-pc-windows-gnullvm",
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
    // `AtomicU128` does not exist on `x86_64` Linux.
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

/// The session of the bare-metal target has the soft-float ABI, no operating
/// system and no NEON, which the crate sees in its cfgs.
#[test]
fn softfloat_sessions_have_no_neon() {
    let print = Command::new(sysroot().join("bin/rustc"))
        .args(["--print", "cfg", "--target", SOFTFLOAT])
        .output()
        .unwrap();
    let cfg = String::from_utf8(print.stdout).unwrap();
    assert!(cfg.contains("target_abi=\"softfloat\"\n"), "{cfg}");
    assert!(!cfg.contains("target_feature"), "{cfg}");

    let facts = captured_for(
        SOFTFLOAT,
        r#"#![no_std]
        pub fn neon() -> bool { cfg!(target_feature = "neon") }
        pub fn softfloat() -> bool { cfg!(target_abi = "softfloat") }
        pub fn bare() -> bool { cfg!(target_os = "none") }
        "#,
    );
    let literals = captured_for(
        SOFTFLOAT,
        r#"#![no_std]
        pub fn neon() -> bool { false }
        pub fn softfloat() -> bool { true }
        pub fn bare() -> bool { true }
        "#,
    );
    assert_eq!(facts.lean_source(), literals.lean_source());

    // A function that asks for NEON compiles, but only a stub of it is
    // captured.
    let source = r#"#![no_std]
        #[target_feature(enable = "neon")]
        pub fn vector(x: u64) -> u64 { x }
        pub fn selected(x: u64) -> u64 {
            if cfg!(target_feature = "neon") {
                return unsafe { vector(x) };
            }
            x
        }
    "#;
    let (fixture, output) = capture_for(SOFTFLOAT, source, &[]);
    let expected = "NEON requires an aarch64 target that enables it";
    assert_refused("vector", &fixture, &output, expected);
    let (stubbed, output) = capture_for(SOFTFLOAT, source, &["--assume-stub", "vector"]);
    assert!(output.status.success(), "{} {}", stdout(&output), stderr(&output));
    let manifest = stubbed.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    for (name, external) in [("vector", true), ("selected", false)] {
        let body = bodies.iter().find(|b| b["identity"].as_str().unwrap().ends_with(name));
        assert_eq!(body.unwrap()["is_external"] == true, external, "{name}");
    }
}

/// s390x aligns `u128` like `u64`, which makes types with one smaller than on
/// x86_64. The captured module declares this layout and the byte order.
#[test]
fn s390x_captures_the_alignment_of_u128() {
    let source = r#"#![no_std]
        pub struct Mixed { pub small: u8, pub wide: u128 }
        pub fn halve(x: &Mixed) -> Mixed { Mixed { small: x.small, wide: x.wide / 2 } }
        pub fn double(x: u128) -> (u128, bool) { x.overflowing_mul(2) }
        const SIZE: usize = size_of::<Mixed>();
        pub fn size() -> usize { SIZE }
        const ALIGN: usize = align_of::<u128>();
        pub fn align() -> usize { ALIGN }
        pub fn native(x: u32) -> [u8; 4] { x.to_ne_bytes() }
        pub fn little(x: u32) -> [u8; 4] { x.to_le_bytes() }
        pub fn big_endian() -> bool { cfg!(target_endian = "big") }
    "#;
    let capture = captured_with_core(S390X, source, &[]);
    let lean = capture.lean_source();
    for part in [
        "public import Trusted.MirSemantics.Boundary\n",
        "\nattribute [instance] Trusted.MirSemantics.bigEndian\n",
        "\nattribute [instance] Trusted.MirAst.s390xLayout\n",
        "    pointerWidthBits := 64,\n",
        "    target := Trusted.MirAst.CaptureTarget.s390xUnknownLinuxGnu\n  }",
        // Size, alignment as a power of two, and field offsets of `Mixed`.
        " 24 3 [16, 0])",
        "Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 24)",
        "Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 8)",
    ] {
        assert_eq!(lean.matches(part).count(), 1, "{part}: {lean}");
    }
    compile_captured_lean_if_trusted_sources_present(&capture.output.join("Captured.lean"));

    let x86 = captured_for(X86_64, source).lean_source();
    assert!(x86.contains(" 32 4 [16, 0])") && !x86.contains("attribute [instance]"), "{x86}");
}

/// powerpc is big-endian and has the pointer width and the alignments of 32-bit
/// Arm. The captured module declares both, and is otherwise that of armv7.
#[test]
fn powerpc_captures_the_layout_of_32_bit_arm() {
    let source = r#"#![no_std]
        pub struct Mixed { pub small: u8, pub wide: u128, pub word: usize }
        pub fn swap(x: &Mixed) -> Mixed {
            Mixed { small: x.small, wide: x.word as u128, word: x.wide as usize }
        }
        pub fn first(x: &[u64]) -> usize { x.len() ^ x[0] as usize }
        pub fn native(x: usize) -> [u8; 4] { x.to_ne_bytes() }
    "#;
    let capture = captured_with_core(POWERPC, source, &[]);
    let lean = capture.lean_source();
    for part in [
        "\nattribute [instance] Trusted.MirSemantics.bigEndian\n\
         attribute [instance] Trusted.MirAst.arm32Layout\n",
        "    pointerWidthBits := 32,\n",
        // Size, alignment as a power of two, and field offsets of `Mixed`.
        " 24 3 [20, 0, 16])",
    ] {
        assert_eq!(lean.matches(part).count(), 1, "{part}: {lean}");
    }
    compile_captured_lean_if_trusted_sources_present(&capture.output.join("Captured.lean"));

    let on_arm = lean
        .replace("attribute [instance] Trusted.MirSemantics.bigEndian\n", "")
        .replace("powerpcUnknownLinuxGnu", "armv7UnknownLinuxGnueabihf");
    assert_eq!(on_arm, captured_for(ARMV7, source).lean_source());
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
    // No toolchain holds the library of the ILP32 target, which is tier 3.
    for target in [AARCH64, ILP32] {
        let fixture = Capture::new(b"pub fn selected() {}");
        let bin = env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin");
        let output = std::process::Command::new(bin)
            .args(["capture", "--crate-name=session", "--scope=crate", "--crate-root"])
            .arg(&fixture.source)
            .arg("--source-file")
            .arg(&fixture.source)
            .args(["--target", target, "--out-dir"])
            .arg(&fixture.output)
            .arg("--sysroot")
            .arg(partial.path())
            .output()
            .unwrap();
        let expected = format!("no standard library for target {target}");
        assert_refused(target, &fixture, &output, &expected);
    }
}

/// Vector code for an x86 target. `core::arch` names its module after the
/// architecture, so the same intrinsics have another path on 32-bit x86. With
/// `std`, `widest` detects the features that select a function.
fn x86_vector_code(target: &str, std: bool) -> String {
    let module = if target == I686 { "x86" } else { "x86_64" };
    let (no_std, widest) = if std { ("", WIDEST) } else { ("#![no_std]", "") };
    format!(
        r#"{no_std}
        use core::arch::{module}::*;

        #[target_feature(enable = "avx2")]
        pub fn load_bytes(src: &[u8; 32]) -> __m256i {{
            unsafe {{ _mm256_loadu_si256(src.as_ptr().cast()) }}
        }}
        #[target_feature(enable = "avx2")]
        pub fn load_words(src: &[u64; 4]) -> __m256i {{
            unsafe {{ _mm256_loadu_si256(src.as_ptr().cast()) }}
        }}
        #[target_feature(enable = "avx512f")]
        pub fn store_words(dst: &mut [u64; 8], value: __m512i) {{
            unsafe {{ _mm512_storeu_si512(dst.as_mut_ptr().cast(), value) }}
        }}
        #[target_feature(enable = "avx2")]
        pub fn narrow(x: __m256i, k: i32) -> __m256i {{
            let y = _mm256_xor_si256(x, _mm256_srli_epi64::<47>(x));
            let product = _mm256_mul_epu32(_mm256_shuffle_epi32::<49>(y), _mm256_set1_epi32(k));
            _mm256_add_epi64(_mm256_slli_epi64::<32>(product), _mm256_set_epi64x(1, 2, 3, 4))
        }}
        #[target_feature(enable = "avx512f")]
        pub fn wide(x: __m512i, k: i32) -> __m512i {{
            let y = _mm512_xor_si512(x, _mm512_srli_epi64::<63>(x));
            let product = _mm512_mul_epu32(_mm512_shuffle_epi32::<78>(y), _mm512_set1_epi32(k));
            let seeds = _mm512_set_epi64(1, 2, 3, 4, 5, 6, 7, 8);
            _mm512_add_epi64(_mm512_slli_epi64::<64>(product), seeds)
        }}
        {widest}
        "#
    )
}

const WIDEST: &str = r#"
        #[target_feature(enable = "avx2")]
        fn bits_256() -> u32 { 256 }
        #[target_feature(enable = "avx512f")]
        fn bits_512() -> u32 { 512 }
        pub fn widest() -> u32 {
            if std::is_x86_feature_detected!("avx512f") {
                return unsafe { bits_512() };
            }
            if std::is_x86_feature_detected!("avx2") {
                return unsafe { bits_256() };
            }
            64
        }
"#;

/// The x86 targets with 32-bit pointers, and their layouts in Lean.
const NARROW_X86: &[(&str, &str)] = &[(I686, "i686Layout"), (X32, "ilp32Layout")];

/// The width of a pointer changes no body of this code. It changes the target
/// and the layout that the program names. The code with `widest` is skipped for
/// a target whose standard library is not installed.
#[test]
fn x86_vector_code_does_not_depend_on_the_pointer_width() {
    for std in [false, true] {
        for feature in [&[][..], &["--target-feature=avx2"], &["--target-feature=avx512f"]] {
            let capture = |target| {
                let capture = if std { capture_for } else { capture_with_core };
                succeeded(target, capture(target, &x86_vector_code(target, std), feature))
            };
            let wide = capture(X86_64).manifest();
            for &(target, layout) in NARROW_X86 {
                if std && skips_without_std(&sysroot(), target, "the code with `widest`") {
                    continue;
                }
                let fixture = capture(target);
                let instance = format!("\nattribute [instance] Trusted.MirAst.{layout}\n");
                assert_eq!(fixture.lean_source().matches(&instance).count(), 1, "{target}");
                let narrow = fixture.manifest();
                assert_eq!(narrow["configuration"]["target"], target);
                assert_eq!(narrow["configuration"]["pointer_bits"], 32);
                assert_eq!(narrow["program"], wide["program"], "{target} {feature:?}");
                let lean = fixture.output.join("Captured.lean");
                compile_captured_lean_if_trusted_sources_present(&lean);
            }
        }
    }
}

/// `u64` has the alignment of `u32` on i686.
#[test]
fn i686_aligns_u64_to_four_bytes() {
    let source = r#"
        #[repr(C)]
        pub struct Pair { a: u32, b: u64 }
        pub fn selected(pair: &Pair) -> u64 { pair.b }
    "#;
    for (target, size, align_log2, offsets) in [(X86_64, 16, 3, [0, 8]), (I686, 12, 2, [0, 4])] {
        let manifest = captured_for(target, source).manifest();
        let layout = &manifest["program"]["bodies"][0]["local_tys"][1]["pointee"]["layout"];
        assert_eq!(layout["size"], size, "{target}: {manifest}");
        assert_eq!(layout["align_log2"], align_log2, "{target}: {manifest}");
        assert_eq!(layout["field_offsets"], json!(offsets), "{target}: {manifest}");
    }
}

/// A fieldless enum has the layout of its tag, so with `repr(u64)` it is also
/// aligned to 4 bytes. `align(8)` raises that, although the tag has 8 bytes.
#[test]
fn i686_aligns_an_enum_like_its_tag() {
    let source = r#"
        #[derive(Clone, Copy)]
        #[repr(u64)]
        pub enum Plain { A = 1, B = 2 }
        #[derive(Clone, Copy)]
        #[repr(u64, align(8))]
        pub enum Raised { A = 1, B = 2 }
        pub fn selected(plain: &Plain, raised: &Raised) -> (Plain, Raised) { (*plain, *raised) }
    "#;
    let types = |target| {
        let manifest = captured_for(target, source).manifest();
        let locals = &manifest["program"]["bodies"][0]["local_tys"];
        [&locals[1]["pointee"], &locals[2]["pointee"]].map(Clone::clone)
    };
    let [plain, raised] = types(I686);
    assert_eq!((&plain["kind"], &plain["tag_repr"]["width"]), (&json!("enum"), &json!("i64")));
    assert_eq!(raised["kind"], "adt_enum", "{raised}");
    let layout = &raised["layout"];
    assert_eq!((&layout["size"], &layout["align_log2"]), (&json!(8), &json!(3)), "{raised}");
    assert_eq!(types(X86_64).map(|ty| ty["kind"].clone()), ["enum", "enum"]);
}

/// A function with a foreign ABI returns a float in an x87 register, which
/// changes the bits of a signaling NaN.
#[test]
fn i686_refuses_foreign_abis() {
    for source in [
        r#"pub extern "C" fn selected(x: f64) -> f64 { x }"#,
        r#"pub extern "C" fn selected(x: u32) -> u32 { x }"#,
        r#"pub extern "system" fn selected(x: u32) -> u32 { x }"#,
        r#"pub fn selected(f: extern "C" fn(u32) -> u32, x: u32) -> u32 { f(x) }"#,
    ] {
        let allow = ["--allow-foreign-exports"];
        let (_, output) = capture_for(X86_64, source, &allow);
        assert!(output.status.success(), "{source}: {} {}", stdout(&output), stderr(&output));
        let (fixture, output) = capture_for(I686, source, &allow);
        assert_refused(source, &fixture, &output, "is unsupported on 32-bit x86");
        assert_eq!(status(&output)["status"], "unsupported");
    }
    captured_for(I686, "pub fn selected(x: f64) -> f64 { x }");
}

/// x32 is `x86_64` with 32-bit pointers. It differs from i686 in the alignment
/// of `u64` and in foreign ABIs, which return floats in SSE registers.
#[test]
fn x32_is_x86_64_with_narrow_pointers() {
    let source = r#"#![no_std]
        #[cfg(all(target_arch = "x86_64", target_pointer_width = "32", target_abi = "x32"))]
        pub extern "C" fn selected(x: f64) -> f64 { x }
        #[repr(C)]
        pub struct Pair { a: u32, b: u64 }
        pub fn second(pair: &Pair) -> u64 { pair.b }
    "#;
    let manifest = captured_with_core(X32, source, &["--allow-foreign-exports"]).manifest();
    assert_eq!(manifest["configuration"]["pointer_bits"], 32);
    let body = |name: &str| {
        let bodies = manifest["program"]["bodies"].as_array().unwrap();
        let found = bodies.iter().find(|b| b["identity"].as_str().unwrap().ends_with(name));
        found.unwrap_or_else(|| panic!("no {name}: {manifest}")).clone()
    };
    body("::selected");
    let layout = body("::second")["local_tys"][1]["pointee"]["layout"].clone();
    assert_eq!((&layout["size"], &layout["align_log2"]), (&json!(16), &json!(3)), "{layout}");
}

/// ILP32 is aarch64 with 32-bit pointers. NEON code is the same program on
/// both. Two `usize` have the size of a `u64`, which keeps its alignment.
#[test]
fn ilp32_is_aarch64_with_narrow_pointers() {
    let neon = format!(
        r#"#![no_std]
        {NEON_IMPORT}
        #[target_feature(enable = "neon")]
        pub fn load_words(src: &[u64; 2]) -> uint64x2_t {{ unsafe {{ vld1q_u64(src.as_ptr()) }} }}
        #[target_feature(enable = "neon")]
        pub fn halves(a: uint64x2_t) -> uint64x2_t {{
            vmull_u32(vmovn_u64(a), vshrn_n_u64::<32>(a))
        }}
        "#
    );
    let wide = captured_for(AARCH64, &neon).manifest();
    let fixture = captured_with_core(ILP32, &neon, &[]);
    let instance = "\nattribute [instance] Trusted.MirAst.ilp32Layout\n";
    assert_eq!(fixture.lean_source().matches(instance).count(), 1, "{}", fixture.lean_source());
    let narrow = fixture.manifest();
    assert_eq!(narrow["configuration"]["pointer_bits"], 32);
    assert_eq!(narrow["program"], wide["program"]);
    compile_captured_lean_if_trusted_sources_present(&fixture.output.join("Captured.lean"));

    let source = r#"#![no_std]
        #[cfg(all(target_arch = "aarch64", target_pointer_width = "32", target_abi = "ilp32"))]
        pub struct Span { start: usize, len: usize, key: u64 }
        pub fn end(x: &Span) -> usize { x.start ^ x.len }
    "#;
    let manifest = captured_with_core(ILP32, source, &[]).manifest();
    let layout = &manifest["program"]["bodies"][0]["local_tys"][1]["pointee"]["layout"];
    assert_eq!((&layout["size"], &layout["align_log2"]), (&json!(16), &json!(3)), "{manifest}");
}
