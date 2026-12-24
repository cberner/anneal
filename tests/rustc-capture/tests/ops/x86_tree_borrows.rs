// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `--experimental-tree-borrows` captures of functions that need x86 features
//! on entry and use references together with raw pointers.

use crate::common::*;

const TREE_BORROWS: &str = "--experimental-tree-borrows";

/// Vectors that go through raw pointers into the arrays of two references.
const XOR32: &str = r#"
use std::arch::x86_64::*;

#[target_feature(enable = "avx2")]
pub fn xor32(a: &[u8; 32], b: &mut [u8; 32]) {
    unsafe {
        let x = _mm256_loadu_si256(a.as_ptr() as *const __m256i);
        let y = _mm256_loadu_si256(b.as_ptr() as *const __m256i);
        _mm256_storeu_si256(b.as_mut_ptr() as *mut __m256i, _mm256_xor_si256(x, y));
    }
}

#[target_feature(enable = "avx512bw")]
pub fn masked(k: u64, a: &[u8; 64], b: &mut [u8; 64]) {
    unsafe {
        let x = _mm512_maskz_loadu_epi8(k, a.as_ptr() as *const i8);
        _mm512_mask_storeu_epi8(b.as_mut_ptr() as *mut i8, k, x);
    }
}
"#;

#[test]
fn one_mode_records_features_and_both_kinds_of_pointer() {
    let reasons = refused(XOR32, &["--report-unsupported"]);
    for name in ["xor32", "masked"] {
        let mixed =
            format!(r#""path":"{name}","reason":"body mixes reference and raw-pointer locals, "#);
        assert!(reasons.contains(&mixed), "{name}: {reasons}");
    }

    let (manifest, lean) = captured(XOR32, &[TREE_BORROWS]);
    assert_eq!(manifest["program"]["mir_profile_version"], 3);
    assert_eq!(manifest["configuration"]["experimental_tree_borrows"], true);
    for (name, features, operations) in [
        ("xor32", &["avx2"][..], &["ptr_read_unaligned", "simd_xor", "ptr_write_unaligned"][..]),
        ("masked", &["avx512bw"], &["x86", "x86"]),
    ] {
        let body = body(&manifest, name);
        assert_eq!(body["target_feature"], serde_json::json!(features), "{name}");
        let kinds: Vec<_> = body["blocks"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(|b| b["terminator"]["op"]["kind"].as_str())
            .collect();
        for operation in operations {
            assert!(kinds.contains(operation), "{name}: {operation} not in {kinds:?}");
        }
    }
    assert!(lean.contains("targetFeature := .avx2"), "{lean}");
}

/// All ways to make a zeroed value are one operation (`CoreCallOp.memZeroed`),
/// which has a rule under Tree Borrows too.
#[test]
fn zeroed_values_are_captured() {
    let source = r#"
use std::arch::x86_64::*;

pub fn bytes() -> [u8; 4] { unsafe { core::mem::zeroed() } }
#[target_feature(enable = "avx")] pub fn ymm() -> __m256i { _mm256_setzero_si256() }
#[target_feature(enable = "avx512f")] pub fn zmm() -> __m512i { _mm512_setzero_si512() }
"#;
    let (manifest, _) = captured(source, &[TREE_BORROWS]);
    for name in ["bytes", "ymm", "zmm"] {
        let op = &body(&manifest, name)["blocks"][0]["terminator"]["op"];
        assert_eq!(op["kind"], "mem_zeroed", "{name}: {op}");
    }
}

/// Tree Borrows does not change who may call such a function.
#[test]
fn calls_must_establish_the_features() {
    let call = |attribute: &str, statements: &str| {
        format!(
            "{XOR32}\n{attribute}\npub fn call(a: &[u8; 32], b: &mut [u8; 32]) {{ {statements} }}"
        )
    };
    let direct = "unsafe { xor32(a, b) }";
    let guarded = r#"if is_x86_feature_detected!("avx2") { unsafe { xor32(a, b) } }"#;
    for (attribute, statements, args) in [
        (r#"#[target_feature(enable = "avx2")]"#, direct, &[TREE_BORROWS][..]),
        ("", guarded, &[TREE_BORROWS]),
        ("", direct, &[TREE_BORROWS, "--target-feature=avx2"]),
    ] {
        let (manifest, _) = captured(&call(attribute, statements), args);
        assert_eq!(manifest["program"]["mir_profile_version"], 3);
        let build = args.len() == 2;
        assert_eq!(manifest["program"]["target_feature"].as_str(), build.then_some("avx2"));
    }
    for (attribute, statements) in [
        ("", direct),
        (r#"#[target_feature(enable = "avx")]"#, direct),
        ("", r#"if !is_x86_feature_detected!("avx2") { unsafe { xor32(a, b) } }"#),
        ("", r#"if is_x86_feature_detected!("avx") { unsafe { xor32(a, b) } }"#),
    ] {
        let reasons = refused(&call(attribute, statements), &[TREE_BORROWS]);
        let expected = "call does not establish target-feature avx2 for ";
        assert!(reasons.contains(expected), "{attribute} {statements}: {reasons}");
    }
}

/// The claim about a concurrent program does not quantify over the answers of
/// detectors.
#[test]
fn concurrent_programs_have_no_features() {
    for (source, expected) in [
        (
            r#"#[target_feature(enable = "avx2")] pub fn needs(x: u64) -> u64 { x }"#,
            "target-feature entry obligations are unsupported",
        ),
        (
            r#"pub fn asks() -> bool { is_x86_feature_detected!("avx2") }"#,
            "unsupported CPU detection context",
        ),
    ] {
        captured(source, &[]);
        captured(source, &[TREE_BORROWS]);
        let reasons = refused(source, &["--concurrent"]);
        assert!(reasons.contains(expected), "{source}: {reasons}");
    }
}
