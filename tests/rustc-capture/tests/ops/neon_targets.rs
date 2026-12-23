// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Capture for the other aarch64 targets that enable NEON.
//!
//! `targets.rs` covers `aarch64-unknown-linux-gnu`. These tests compare the
//! others with it. CI installs no standard library for them, so the crates are
//! `no_std` except for one with the detector.

use anneal_testkit::skips_without_std;

use super::{
    common::*,
    targets::{AARCH64, capture_with_core, captured_for, captured_with_core},
};

/// Each triple with its `Trusted.MirAst.CaptureTarget` constructor and the
/// value of `cfg(target_os)`.
const TARGETS: [(&str, &str, &str); 3] = [
    ("aarch64-linux-android", "aarch64LinuxAndroid", "android"),
    ("aarch64-apple-darwin", "aarch64AppleDarwin", "macos"),
    ("aarch64-pc-windows-msvc", "aarch64PcWindowsMsvc", "windows"),
];

/// The load and store helpers of `xxh3`, an intrinsic on registers, and both
/// forms of the test for NEON. The compiler evaluates the assertions about
/// layouts for the target that it compiles for.
const SHARED: &str = r#"
    use core::arch::aarch64::*;
    const _: () = {
        assert!(size_of::<[u8; 16]>() == 16 && align_of::<[u8; 16]>() == 1);
        assert!(size_of::<[u64; 2]>() == 16 && align_of::<[u64; 2]>() == 8);
        assert!(size_of::<uint8x16_t>() == 16 && align_of::<uint8x16_t>() == 16);
        assert!(size_of::<uint64x2_t>() == 16 && align_of::<uint64x2_t>() == 16);
        assert!(size_of::<uint32x2_t>() == 8 && align_of::<uint32x2_t>() == 8);
        assert!(size_of::<usize>() == 8 && align_of::<usize>() == 8);
        assert!(size_of::<u128>() == 16 && align_of::<u128>() == 16);
        assert!(u16::from_ne_bytes([1, 0]) == 1);
    };
    #[target_feature(enable = "neon")]
    pub fn load_bytes(src: &[u8; 16]) -> uint8x16_t { unsafe { vld1q_u8(src.as_ptr()) } }
    #[target_feature(enable = "neon")]
    pub fn load_words(src: &[u64; 2]) -> uint64x2_t { unsafe { vld1q_u64(src.as_ptr()) } }
    #[target_feature(enable = "neon")]
    pub fn store_words(dst: &mut [u64; 2], value: uint64x2_t) {
        unsafe { vst1q_u64(dst.as_mut_ptr(), value) }
    }
    #[target_feature(enable = "neon")]
    pub fn halves(a: uint64x2_t) -> uint64x2_t { vmull_u32(vmovn_u64(a), vshrn_n_u64::<32>(a)) }
    pub fn compiled() -> bool { cfg!(target_feature = "neon") }
"#;

/// The macro tests `cfg!(target_feature = "neon")` before it calls the
/// detector, which only `std` has.
const DETECTED: &str = r#"
    pub fn detected() -> bool { std::arch::is_aarch64_feature_detected!("neon") }
"#;

/// The crate with the detector is skipped for a target whose standard library
/// is not installed.
#[test]
fn each_target_captures_the_program_of_linux() {
    let no_std = format!("#![no_std]\n{SHARED}");
    for (source, detectors) in [(no_std, 0), (format!("{SHARED}{DETECTED}"), 1)] {
        let linux = captured_for(AARCH64, &source).lean_source();
        assert_eq!(linux.matches("CoreCallOp.neonDetect").count(), detectors, "{linux}");
        for (target, ctor, _) in TARGETS {
            let own = if detectors == 0 {
                captured_with_core(target, &source, &[])
            } else if skips_without_std(&sysroot(), target, "the crate with the detector") {
                continue;
            } else {
                captured_for(target, &source)
            };
            let lean = own.lean_source();
            assert_eq!(lean.matches(ctor).count(), 1, "{target}: {lean}");
            assert_eq!(lean.replace(ctor, "aarch64UnknownLinuxGnu"), linux, "{target}");
            // `Trusted.MirAst.CaptureTarget` has the constructor.
            compile_captured_lean_if_trusted_sources_present(&own.output.join("Captured.lean"));
        }
    }
}

#[test]
fn each_target_captures_its_own_cfg() {
    for (target, _, os) in TARGETS {
        let source = format!(
            r#"#![no_std]
            #[cfg(target_os = "{os}")]
            pub fn native() -> u64 {{ 1234 }}
            #[cfg(not(target_os = "{os}"))]
            pub fn native() -> u64 {{ 5678 }}
            "#
        );
        let lean = captured_with_core(target, &source, &[]).lean_source();
        assert!(lean.contains("(BitVec.ofNat 128 1234)"), "{target}: {lean}");
    }
}

#[test]
fn each_target_refuses_what_is_not_modeled_for_it() {
    let source = r#"#![no_std]
        use core::arch::aarch64::*;
        #[target_feature(enable = "sve")]
        pub fn sve() {}
        // The default processor of a target may have this feature. A function
        // that asks for it is refused all the same.
        #[target_feature(enable = "sha3")]
        pub fn sha3() {}
        pub fn subtract(a: uint64x2_t) -> uint64x2_t { unsafe { vsubq_u64(a, a) } }
        // What this ABI means depends on the system. Only Linux is modeled.
        pub extern "system" fn system() {}
        pub fn supported() -> u64 { 7 }
    "#;
    let features = "target-feature entry obligations are unsupported";
    let expected = [
        ("sve", features),
        ("sha3", features),
        ("subtract", "unsupported NEON intrinsic or immediate"),
        ("system", "ABI System { unwind: false } is unsupported"),
    ];
    for (target, _, _) in TARGETS {
        let extra = ["--allow-foreign-exports", "--report-unsupported"];
        let (fixture, output) = capture_with_core(target, source, &extra);
        assert_refused(target, &fixture, &output, "4 required obligations are unsupported");
        let report = status(&output);
        for (item, reason) in expected {
            let refusals = report["report"]["by_item"][item].to_string();
            assert!(refusals.contains(reason), "{target}: {item}: {report}");
        }
        for (extra, reason) in [
            (&["--concurrent"][..], "--concurrent does not support aarch64"),
            (&["--target-feature", "avx2"], "--target-feature requires an x86_64 target"),
        ] {
            let source = "#![no_std] pub fn selected() {}";
            let (fixture, output) = capture_with_core(target, source, extra);
            assert_refused(target, &fixture, &output, reason);
        }
    }
}
