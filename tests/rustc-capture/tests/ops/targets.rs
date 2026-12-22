// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Capture for each admitted target, on an x86-64 host.

use std::process::Output;

use super::common::*;

const X86_64: &str = "x86_64-unknown-linux-gnu";
const AARCH64: &str = "aarch64-unknown-linux-gnu";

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

#[test]
fn unmodeled_targets_are_refused_before_the_compiler_runs() {
    for target in [
        "x86_64-unknown-linux-musl",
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
const FORGED: [&str; 14] = [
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

#[test]
fn aarch64_target_features_and_vendor_intrinsics_are_refused() {
    for (name, source, expected) in [
        (
            "NEON function",
            r#"
            #[target_feature(enable = "neon")]
            pub fn selected(x: u64) -> u64 { x }
            "#,
            "target-feature entry obligations are unsupported",
        ),
        (
            "NEON detector",
            r#"
            pub fn selected() -> bool { std::arch::is_aarch64_feature_detected!("neon") }
            "#,
            "unsupported CPU feature detector",
        ),
        (
            "NEON intrinsic",
            r#"
            use core::arch::aarch64::{uint64x2_t, veorq_u64};
            pub fn selected(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
                unsafe { veorq_u64(a, b) }
            }
            "#,
            "unsupported core/alloc call",
        ),
        (
            "SVE function",
            r#"
            #[target_feature(enable = "sve")]
            pub fn selected(x: u64) -> u64 { x }
            "#,
            "target-feature entry obligations are unsupported",
        ),
    ] {
        let (fixture, output) = capture_for(AARCH64, source, &[]);
        assert_refused(name, &fixture, &output, expected);
        assert_eq!(status(&output)["status"], "unsupported", "{name}: {}", status(&output));
    }
    // An x86 detector, feature, or vendor module does not exist on this
    // target, so the compiler itself refuses it.
    for source in [
        r#"pub fn selected() -> bool { std::is_x86_feature_detected!("avx2") }"#,
        r#"#[target_feature(enable = "avx2")] pub fn selected(x: u64) -> u64 { x }"#,
        "pub use core::arch::x86_64::__m128i;",
    ] {
        let (fixture, output) = capture_for(AARCH64, source, &[]);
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
