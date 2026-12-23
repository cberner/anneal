// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `#[target_feature]` sets, CPU feature detectors, and the calls that need
//! one or the other.

use super::targets::{capture_for, capture_with_core, captured_for};
use crate::common::*;

/// The features that `name` asks a detector for, in the order of its blocks.
fn detected<'a>(manifest: &'a serde_json::Value, name: &str) -> Vec<&'a str> {
    let blocks = body(manifest, name)["blocks"].as_array().unwrap();
    blocks
        .iter()
        .map(|b| &b["terminator"]["op"])
        .filter(|op| op["kind"] == "x86_detect")
        .map(|op| op["feature"].as_str().unwrap())
        .collect()
}

/// The features that raptorq needs together.
#[test]
fn feature_sets_are_recorded() {
    let sets: [(&str, &[&str]); 6] = [
        ("avx2", &["avx2"]),
        ("ssse3", &["ssse3"]),
        ("avx2_bmi1", &["avx2", "bmi1"]),
        ("avx512bw", &["avx512bw", "avx512f"]),
        ("gfni", &["avx512bw", "avx512f", "gfni"]),
        // One attribute can list several features, in any order.
        ("listed", &["avx2", "pclmulqdq", "sse4.1"]),
    ];
    let source = sets
        .iter()
        .map(|(name, features)| {
            let attributes = match *name {
                "listed" => r#"#[target_feature(enable = "sse4.1,avx2,pclmulqdq")]"#.to_owned(),
                _ => {
                    let attribute = |f: &&str| format!("#[target_feature(enable = \"{f}\")]\n");
                    features.iter().rev().map(attribute).collect()
                }
            };
            format!("{attributes}\npub fn tf_{name}(x: u64) -> u64 {{ x }}\n")
        })
        .collect::<String>();
    let (manifest, lean) = captured(&source, &[]);
    assert_eq!(manifest["program"]["mir_profile_version"], 2);
    for (name, features) in sets {
        let body = body(&manifest, &format!("tf_{name}"));
        assert_eq!(body["target_feature"], serde_json::json!(features), "{name}");
        let ctors: Vec<_> =
            features.iter().map(|f| format!(".{}", f.replace(['.', '-'], "_"))).collect();
        // Two sets have a name of their own.
        let field = match features {
            ["avx2" | "avx512f"] => format!("targetFeature := {}", ctors[0]),
            _ => format!("targetFeature := [{}]", ctors.join(", ")),
        };
        assert!(lean.contains(&field), "{field}: {lean}");
    }
}

/// Every feature that the pinned `is_x86_feature_detected!` accepts, except
/// for the synonym `abm` and three deprecated names, in the order of
/// `library/std_detect/src/detect/arch/x86.rs`.
const DETECTED: &str = "
    aes pclmulqdq rdrand rdseed tsc mmx sse sse2 sse3 ssse3 sse4.1 sse4.2 sse4a sha avx avx2
    sha512 sm3 sm4 avx512f avx512cd avx512er avx512pf avx512bw avx512dq avx512vl avx512ifma
    avx512vbmi avx512vpopcntdq avx512vbmi2 gfni vaes vpclmulqdq avx512vnni avx512bitalg
    avx512bf16 avx512vp2intersect avx512fp16 avxifma avxneconvert avxvnni avxvnniint16
    avxvnniint8 amx-tile amx-int8 amx-bf16 amx-fp16 amx-complex amx-avx512 amx-fp8 amx-movrs
    amx-tf32 apxf avx10.1 avx10.2 f16c fma bmi1 bmi2 lzcnt tbm popcnt fxsr xsave xsaveopt
    xsaves xsavec cmpxchg16b clflushopt kl widekl adx rtm movbe movrs ermsb xop
";

#[test]
fn every_detector_names_its_own_feature() {
    let gates = [
        "x86_amx_intrinsics",
        "apx_target_feature",
        "avx10_target_feature",
        "clflushopt_target_feature",
        "movrs_target_feature",
        "xop_target_feature",
    ];
    let mut source = format!("#![feature({})]\n", gates.join(", "));
    for (i, feature) in DETECTED.split_whitespace().enumerate() {
        source += &format!("pub fn d{i}() -> bool {{ is_x86_feature_detected!(\"{feature}\") }}\n");
    }
    // A synonym reaches the detector of the feature that it stands for.
    source += "pub fn abm() -> bool { is_x86_feature_detected!(\"abm\") }\n";
    let allow = gates.map(|gate| format!("--allow-unstable-feature={gate}"));
    let mut args: Vec<_> = allow.iter().map(String::as_str).collect();
    // Keep all bodies in one Lean module.
    args.push("--shard-min-bodies=100");
    let (manifest, lean) = captured(&source, &args);
    for (i, feature) in DETECTED.split_whitespace().enumerate() {
        assert_eq!(detected(&manifest, &format!("d{i}")), [feature]);
        let ctor = feature.replace(['.', '-'], "_");
        let op = format!("(Trusted.MirAst.CoreCallOp.x86Detect .{ctor} false)");
        assert!(lean.contains(&op), "{op}");
    }
    assert_eq!(detected(&manifest, "abm"), ["lzcnt"]);
}

/// The backends of a dispatcher in the style of raptorq.
const BACKENDS: &str = r#"
#[target_feature(enable = "gfni", enable = "avx512f", enable = "avx512bw")]
pub unsafe fn gfni(x: u64) -> u64 { x }
#[target_feature(enable = "avx512f", enable = "avx512bw")]
pub unsafe fn avx512(x: u64) -> u64 { x }
#[target_feature(enable = "avx2")]
#[target_feature(enable = "bmi1")]
pub unsafe fn avx2_bmi1(x: u64) -> u64 { x }
#[target_feature(enable = "avx2")]
pub unsafe fn avx2(x: u64) -> u64 { x }
#[target_feature(enable = "ssse3")]
pub unsafe fn ssse3(x: u64) -> u64 { x }
#[target_feature(enable = "f16c")]
pub unsafe fn f16c(x: u64) -> u64 { x }
"#;

#[test]
fn dispatchers_may_combine_detectors() {
    let source = BACKENDS.to_owned()
        + r#"
pub fn nested(x: u64) -> u64 {
    if is_x86_feature_detected!("avx512f") && is_x86_feature_detected!("avx512bw") {
        if is_x86_feature_detected!("gfni") {
            unsafe { return gfni(x); }
        }
        unsafe { return avx512(x); }
    }
    if is_x86_feature_detected!("avx2") {
        unsafe { return avx2(x); }
    }
    if is_x86_feature_detected!("ssse3") {
        unsafe { return ssse3(x); }
    }
    x
}
pub fn let_bound(x: u64) -> u64 {
    let both = is_x86_feature_detected!("avx2") && is_x86_feature_detected!("bmi1");
    if both { unsafe { avx2_bmi1(x) } } else { x }
}
pub fn early_return(x: u64) -> u64 {
    if !is_x86_feature_detected!("avx2") {
        return x;
    }
    unsafe { avx2(x) }
}
pub fn in_loop(mut x: u64) -> u64 {
    if is_x86_feature_detected!("avx2") {
        while x > 9 {
            x = unsafe { avx2(x >> 1) };
        }
    }
    x
}
pub fn asks_for_the_rest(x: u64) -> u64 {
    if is_x86_feature_detected!("f16c") && is_x86_feature_detected!("avx") {
        unsafe { f16c(x) }
    } else {
        x
    }
}
#[target_feature(enable = "bmi1")]
pub fn has_a_part(x: u64) -> u64 {
    if is_x86_feature_detected!("avx2") { unsafe { avx2_bmi1(x) } } else { x }
}
"#;
    let (manifest, _) = captured(&source, &[]);
    assert_eq!(detected(&manifest, "nested"), ["avx512f", "avx512bw", "gfni", "avx2", "ssse3"]);
    assert_eq!(detected(&manifest, "let_bound"), ["avx2", "bmi1"]);
}

#[test]
fn calls_without_all_reports_are_refused() {
    for (missing, statements) in [
        // Another detector, even if its feature implies the one that the callee
        // needs, or only some of those that it needs.
        ("avx2", r#"if is_x86_feature_detected!("ssse3") { return unsafe { avx2(x) } }"#),
        ("avx2", r#"if is_x86_feature_detected!("avx512f") { return unsafe { avx2(x) } }"#),
        ("avx512bw", r#"if is_x86_feature_detected!("avx512f") { return unsafe { avx512(x) } }"#),
        ("gfni", r#"if is_x86_feature_detected!("avx512bw") { return unsafe { gfni(x) } }"#),
        ("bmi1", r#"if is_x86_feature_detected!("avx2") { return unsafe { avx2_bmi1(x) } }"#),
        // The feature implies AVX, but its detector does not check it.
        ("avx", r#"if is_x86_feature_detected!("f16c") { return unsafe { f16c(x) } }"#),
        // The wrong branch, either of two, or none.
        ("avx2", r#"if !is_x86_feature_detected!("avx2") { return unsafe { avx2(x) } }"#),
        (
            "avx2",
            r#"if is_x86_feature_detected!("avx2") || is_x86_feature_detected!("bmi1") {
                return unsafe { avx2_bmi1(x) }
            }"#,
        ),
        ("avx2", "return unsafe { avx2(x) };"),
        ("avx2", r#"is_x86_feature_detected!("avx2"); return unsafe { avx2(x) };"#),
        // The answer does not decide, or has changed.
        (
            "avx2",
            r#"let mut ok = is_x86_feature_detected!("avx2");
            if x > 9 { ok = true; }
            if ok { return unsafe { avx2(x) } }"#,
        ),
        (
            "avx2",
            r#"let mut ok = is_x86_feature_detected!("avx2");
            set(&mut ok);
            if ok { return unsafe { avx2(x) } }"#,
        ),
        // Only this function counts, not what its caller has checked.
        ("avx2", r#"if known() { return unsafe { avx2(x) } }"#),
    ] {
        let source = format!(
            "{BACKENDS}
            pub fn set(flag: &mut bool) {{ *flag = true; }}
            pub fn known() -> bool {{ is_x86_feature_detected!(\"avx2\") }}
            pub fn dispatch(x: u64) -> u64 {{ {statements} x }}"
        );
        let reasons = refused(&source, &[]);
        let expected = format!("dispatch does not establish target-feature {missing} for ");
        assert!(reasons.contains(&expected), "{statements}: {reasons}");
    }
}

/// Features that a function does not require in the way that the profile
/// records, or that rustc forces on it, stay refused.
#[test]
fn other_entry_requirements_are_refused() {
    for (source, args) in [
        (
            r#"pub struct S;
            impl S {
                #[target_feature(enable = "aes")]
                pub fn method(x: u64) -> u64 { x }
            }"#,
            &[][..],
        ),
        (
            r#"#![feature(effective_target_features)]
            #[unsafe(force_target_feature(enable = "aes"))]
            pub fn forced(x: u64) -> u64 { x }"#,
            &["--allow-unstable-feature=effective_target_features"],
        ),
    ] {
        let reasons = refused(source, args);
        let expected = "target-feature entry obligations are unsupported";
        assert!(reasons.contains(expected), "{source}: {reasons}");
    }
}

/// A function that needs what every CPU of its target has can be called without
/// a detector. That is more on some targets than on others.
#[test]
fn each_target_has_its_own_baseline() {
    let features = ["sse2", "sse3", "cmpxchg16b", "sse4.1", "sse4.2"];
    for (target, had) in [
        ("x86_64-unknown-linux-gnu", 1),
        ("x86_64-unknown-linux-musl", 1),
        ("i686-unknown-linux-gnu", 1),
        ("x86_64-unknown-linux-gnux32", 1),
        ("x86_64-pc-windows-msvc", 3),
        ("x86_64-apple-darwin", 4),
    ] {
        for (i, feature) in features.into_iter().enumerate() {
            let source = format!(
                "#![no_std]
                #[target_feature(enable = \"{feature}\")]
                pub fn fast(x: u64) -> u64 {{ x }}
                pub fn entry(x: u64) -> u64 {{ unsafe {{ fast(x) }} }}"
            );
            let (fixture, out) = capture_with_core(target, &source, &[]);
            if i < had {
                assert!(out.status.success(), "{target} {feature}: {}", stdout(&out));
                let lean = fixture.output.join("Captured.lean");
                compile_captured_lean_if_trusted_sources_present(&lean);
            } else {
                let expected = format!("entry does not establish target-feature {feature} for ");
                assert_refused(target, &fixture, &out, &expected);
            }
        }
    }
}

/// On macOS a run may also ask only once for each other feature whose detector
/// reads whether the operating system saves the registers of AVX-512.
#[test]
fn a_macos_run_detects_each_avx512_feature_at_most_once() {
    let macos = "x86_64-apple-darwin";
    let source = |asked: [&str; 2]| {
        let ask = asked.map(|feature| format!("std::is_x86_feature_detected!(\"{feature}\")"));
        format!("pub fn selected() -> bool {{ {} & {} }}", ask[0], ask[1])
    };
    captured_for(macos, &source(["avx512f", "avx512bw"]));
    captured_for(macos, &source(["gfni", "gfni"]));
    for (feature, name) in [("avx512bw", "AVX-512BW"), ("avx512vbmi", "AVX-512VBMI")] {
        let twice = source([feature, feature]);
        captured_for("x86_64-unknown-linux-gnu", &twice);
        let (fixture, out) = capture_for(macos, &twice, &[]);
        assert_refused(feature, &fixture, &out, &format!("selected` can detect {name} twice"));
    }
}
