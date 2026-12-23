// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The x86 intrinsics of the GF(256) kernels in `raptorq`.

use crate::{common::*, targets::captured_with_core};

/// Each function with its feature, its signature, its call, and the operation
/// that capture records for it.
#[rustfmt::skip]
const INTRINSICS: &[(&str, &str, &str, &str)] = &[
    ("sse2", "(p: *const __m128i) -> __m128i", "_mm_loadu_si128(p)", r#"{"kind":"ptr_read_unaligned","mutability":"shared","ty":XMM}"#),
    ("sse2", "(p: *mut __m128i, a: __m128i)", "_mm_storeu_si128(p, a)", r#"{"kind":"ptr_write_unaligned","ty":XMM}"#),
    ("sse2", "(a: __m128i, b: __m128i) -> __m128i", "_mm_xor_si128(a, b)", r#"{"kind":"simd_xor","ty":XMM}"#),
    ("sse2", "(a: __m128i, b: __m128i) -> __m128i", "_mm_and_si128(a, b)", r#"{"kind":"simd_and","ty":XMM}"#),
    ("sse2", "(a: i8) -> __m128i", "_mm_set1_epi8(a)", r#"{"kind":"x86","op":{"kind":"set1_epi8","vector":"m128i"}}"#),
    ("sse2", "(a: __m128i) -> __m128i", "_mm_srli_epi64(a, 4)", r#"{"kind":"x86_srli_epi64","ty":XMM,"imm":4}"#),
    ("ssse3", "(a: __m128i, b: __m128i) -> __m128i", "_mm_shuffle_epi8(a, b)", r#"{"kind":"x86","op":{"kind":"shuffle_epi8","vector":"m128i"}}"#),
    ("bmi1", "(a: u32, c: u32) -> u32", "_bextr2_u32(a, c)", r#"{"kind":"x86","op":{"kind":"bextr2_u32"}}"#),
    ("avx", "(p: *const __m256i) -> __m256i", "_mm256_loadu_si256(p)", r#"{"kind":"ptr_read_unaligned","mutability":"shared","ty":YMM}"#),
    ("avx", "(p: *mut __m256i, a: __m256i)", "_mm256_storeu_si256(p, a)", r#"{"kind":"ptr_write_unaligned","ty":YMM}"#),
    ("avx2", "(a: __m256i, b: __m256i) -> __m256i", "_mm256_xor_si256(a, b)", r#"{"kind":"simd_xor","ty":YMM}"#),
    ("avx2", "(a: __m256i, b: __m256i) -> __m256i", "_mm256_and_si256(a, b)", r#"{"kind":"simd_and","ty":YMM}"#),
    ("avx2", "(a: __m256i, b: __m256i) -> __m256i", "_mm256_andnot_si256(a, b)", r#"{"kind":"x86","op":{"kind":"mm256_andnot_si256"}}"#),
    ("avx", "(a: i8) -> __m256i", "_mm256_set1_epi8(a)", r#"{"kind":"x86","op":{"kind":"set1_epi8","vector":"m256i"}}"#),
    ("avx", "(a: i32) -> __m256i", "_mm256_set1_epi32(a)", r#"{"kind":"x86_set1_epi32","ty":YMM}"#),
    ("avx", "(a: i64) -> __m256i", "_mm256_set1_epi64x(a)", r#"{"kind":"simd_splat","ty":YMM}"#),
    ("avx", "(a: i64) -> __m256i", "_mm256_set_epi64x(1, 2, 3, a)", r#"{"kind":"x86_set_epi64","ty":YMM}"#),
    ("avx", "() -> __m256i", "_mm256_setzero_si256()", r#"{"kind":"mem_zeroed","ty":YMM}"#),
    ("avx2", "(a: __m256i) -> __m256i", "_mm256_srli_epi64(a, 4)", r#"{"kind":"x86_srli_epi64","ty":YMM,"imm":4}"#),
    ("avx2", "(a: __m256i, b: __m256i) -> __m256i", "_mm256_shuffle_epi8(a, b)", r#"{"kind":"x86","op":{"kind":"shuffle_epi8","vector":"m256i"}}"#),
    ("avx2", "(a: __m256i, b: __m256i) -> __m256i", "_mm256_cmpeq_epi8(a, b)", r#"{"kind":"x86","op":{"kind":"mm256_cmpeq_epi8"}}"#),
    ("avx512f", "(p: *const __m512i) -> __m512i", "_mm512_loadu_si512(p)", r#"{"kind":"ptr_read_unaligned","mutability":"shared","ty":ZMM}"#),
    ("avx512f", "(p: *mut __m512i, a: __m512i)", "_mm512_storeu_si512(p, a)", r#"{"kind":"ptr_write_unaligned","ty":ZMM}"#),
    ("avx512f", "(a: __m512i, b: __m512i) -> __m512i", "_mm512_xor_si512(a, b)", r#"{"kind":"simd_xor","ty":ZMM}"#),
    ("avx512f", "(a: __m512i, b: __m512i) -> __m512i", "_mm512_and_si512(a, b)", r#"{"kind":"simd_and","ty":ZMM}"#),
    ("avx512f", "(a: i8) -> __m512i", "_mm512_set1_epi8(a)", r#"{"kind":"x86","op":{"kind":"set1_epi8","vector":"m512i"}}"#),
    ("avx512f", "(a: i64) -> __m512i", "_mm512_set1_epi64(a)", r#"{"kind":"simd_splat","ty":ZMM}"#),
    ("avx512f", "(a: __m512i) -> __m512i", "_mm512_srli_epi64(a, 4)", r#"{"kind":"x86_srli_epi64","ty":ZMM,"imm":4}"#),
    ("avx512f", "(a: __m128i) -> __m512i", "_mm512_broadcast_i32x4(a)", r#"{"kind":"x86","op":{"kind":"mm512_broadcast_i32x4"}}"#),
    ("avx512bw", "(a: __m512i, b: __m512i) -> __m512i", "_mm512_shuffle_epi8(a, b)", r#"{"kind":"x86","op":{"kind":"shuffle_epi8","vector":"m512i"}}"#),
    ("avx512bw", "(k: u64, a: __m512i) -> __m512i", "_mm512_maskz_mov_epi8(k, a)", r#"{"kind":"x86","op":{"kind":"mm512_maskz_mov_epi8"}}"#),
    ("avx512bw", "(k: u64, p: *const i8) -> __m512i", "_mm512_maskz_loadu_epi8(k, p)", r#"{"kind":"x86","op":{"kind":"mm512_maskz_loadu_epi8"}}"#),
    ("avx512bw", "(p: *mut i8, k: u64, a: __m512i)", "_mm512_mask_storeu_epi8(p, k, a)", r#"{"kind":"x86","op":{"kind":"mm512_mask_storeu_epi8"}}"#),
    ("avx512f,gfni", "(x: __m512i, a: __m512i) -> __m512i", "_mm512_gf2p8affine_epi64_epi8(x, a, 0)", r#"{"kind":"x86","op":{"kind":"mm512_gf2p8affine_epi64_epi8","imm":0}}"#),
];

/// A crate with one function for each `(features, signature, call)`.
fn source<'a>(functions: impl IntoIterator<Item = (&'a str, &'a str, &'a str)>) -> String {
    let mut out =
        "use std::arch::x86_64::*;\n#[allow(unused_unsafe)]\nmod calls {\nuse super::*;\n"
            .to_owned();
    for (i, (features, signature, call)) in functions.into_iter().enumerate() {
        if !features.is_empty() {
            out += &format!("#[target_feature(enable = \"{features}\")]\n");
        }
        out += &format!("pub unsafe fn f{i}{signature} {{ unsafe {{ {call} }} }}\n");
    }
    out + "}\n"
}

#[test]
fn raptorq_intrinsics_are_recorded() {
    let functions =
        INTRINSICS.iter().map(|(features, signature, call, _)| (*features, *signature, *call));
    let (manifest, _) = captured(&source(functions), &[]);
    for (i, (_, _, call, op)) in INTRINSICS.iter().enumerate() {
        let vector = |lanes: u64, align: u64| {
            serde_json::json!({
                "kind": "simd",
                "elem": { "kind": "int", "width": "i64", "signed": true },
                "lanes": lanes,
                "align_log2": align,
            })
            .to_string()
        };
        let want = op
            .replace("XMM", &vector(2, 4))
            .replace("YMM", &vector(4, 5))
            .replace("ZMM", &vector(8, 6));
        let want: serde_json::Value = serde_json::from_str(&want).unwrap();
        let got = &body(&manifest, &format!("calls::f{i}"))["blocks"][0]["terminator"]["op"];
        assert_eq!(*got, want, "{call}");
    }
}

/// Each x86 target records the same operations. An `i686` crate imports the
/// intrinsics from `core::arch::x86`.
#[test]
fn every_x86_target_records_the_same_operations() {
    let functions =
        INTRINSICS.iter().map(|(features, signature, call, _)| (*features, *signature, *call));
    let source = format!("#![no_std]\n{}", source(functions)).replace("std::arch", "core::arch");
    let bodies = |target: &str| {
        let source = match target.starts_with("i686") {
            true => source.replace("core::arch::x86_64", "core::arch::x86"),
            false => source.clone(),
        };
        captured_with_core(target, &source, &[]).manifest()["program"]["bodies"].clone()
    };
    let gnu = bodies("x86_64-unknown-linux-gnu");
    assert_eq!(gnu.as_array().unwrap().len(), INTRINSICS.len());
    for target in [
        "x86_64-unknown-linux-musl",
        "x86_64-pc-windows-msvc",
        "x86_64-apple-darwin",
        "x86_64-unknown-linux-gnux32",
        "i686-unknown-linux-gnu",
    ] {
        assert_eq!(bodies(target), gnu, "{target}");
    }
}

/// Every intrinsic needs the features of its own attribute.
#[test]
fn intrinsics_need_their_own_features() {
    let mut functions = Vec::new();
    let mut wanted = Vec::new();
    for (features, signature, call, _) in INTRINSICS {
        let (has, missing) = match *features {
            // Every x86-64 CPU has it.
            "sse2" => continue,
            "bmi1" => ("avx2", "bmi1"),
            "avx2" => ("avx", "avx2"),
            "avx512f" => ("avx2", "avx512f"),
            "avx512bw" => ("avx512f", "avx512bw"),
            "avx512f,gfni" => ("avx512f", "gfni"),
            missing => ("", missing),
        };
        functions.push((has, *signature, *call));
        let name = call.split('(').next().unwrap();
        wanted.push(format!("::{name} requires target-feature {missing}\""));
    }
    let reasons = refused(&source(functions), &["--report-unsupported"]);
    for want in wanted {
        assert!(reasons.contains(&want), "{want}: {reasons}");
    }
}

/// Relatives of the modeled intrinsics, and operations of other kinds.
#[test]
fn other_intrinsics_are_refused_by_name() {
    let functions = [
        ("sse2", "(a: __m128i, b: __m128i) -> __m128i", "_mm_andnot_si128(a, b)"),
        ("sse2", "() -> __m128i", "_mm_setzero_si128()"),
        ("sse2", "(a: __m128i) -> __m128i", "_mm_slli_epi64(a, 4)"),
        ("avx2", "(a: __m256i, b: __m256i) -> __m256i", "_mm256_adds_epu8(a, b)"),
        ("avx2", "(a: __m256i, b: __m256i) -> __m256i", "_mm256_cmpeq_epi16(a, b)"),
        ("avx512bw", "(a: __m512i, b: __m512i) -> u64", "_mm512_cmpeq_epi8_mask(a, b)"),
        (
            "avx512bw",
            "(s: __m512i, k: u64, a: __m512i) -> __m512i",
            "_mm512_mask_mov_epi8(s, k, a)",
        ),
        (
            "avx512bw",
            "(s: __m512i, k: u64, p: *const i8) -> __m512i",
            "_mm512_mask_loadu_epi8(s, k, p)",
        ),
        ("avx512bw", "(k: u32, p: *const i16) -> __m512i", "_mm512_maskz_loadu_epi16(k, p)"),
        ("avx512f,gfni", "(a: __m512i, b: __m512i) -> __m512i", "_mm512_gf2p8mul_epi8(a, b)"),
        (
            "avx,gfni",
            "(a: __m256i, b: __m256i) -> __m256i",
            "_mm256_gf2p8affine_epi64_epi8(a, b, 0)",
        ),
        ("bmi1", "(a: u64, c: u64) -> u64", "_bextr2_u64(a, c)"),
        ("bmi1", "(a: u32, s: u32, l: u32) -> u32", "_bextr_u32(a, s, l)"),
    ];
    let reasons = refused(&source(functions), &["--report-unsupported"]);
    for (_, _, call) in functions {
        let name = call.split('(').next().unwrap();
        // The second module has the intrinsics that need a 64-bit CPU.
        let x86 = reasons
            .split("unsupported x86 intrinsic or immediate in ")
            .skip(1)
            .any(|path| path.split(' ').next().unwrap().ends_with(&format!("::{name}")));
        let x86_64 = format!("unsupported core/alloc call `core::core_arch::x86_64::bmi::{name}`");
        assert!(x86 || reasons.contains(&x86_64), "{call}: {reasons}");
    }
}
