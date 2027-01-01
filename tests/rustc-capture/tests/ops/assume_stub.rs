// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Capture-side `#[anneal::assume_stub]` and `--assume-stub` isolation and
//! Schema v5 stub emission.

use serde_json::Value;

use crate::common::*;

pub(crate) fn run_assume_stub_cli_and_attr_isolate_asm_target_feature_and_foreign_mod() {
    // 1. Positive CLI `--assume-stub` on a stable crate (no `register_tool`):
    //    stubs an `InlineAsm` fn, a `#[target_feature]` fn (with an internal
    //    `AnonConst` array repeat), an `AssocFn` with `InlineAsm`, and a
    //    `ForeignMod` `extern "Rust"` fn, allowing whole-crate capture of
    //    surrounding portable functions and callers of stubbed items.
    let cli_source = br#"#![no_std]

pub struct Arch;

impl Arch {
    pub fn assoc_asm(x: u32) -> u32 {
        let out: u32;
        unsafe {
            core::arch::asm!("mov {0:e}, {1:e}", out(reg) out, in(reg) x, options(pure, nomem, nostack));
        }
        out
    }
}

pub fn asm_leaf(x: u32) -> u32 {
    let out: u32;
    unsafe {
        core::arch::asm!("mov {0:e}, {1:e}", out(reg) out, in(reg) x, options(pure, nomem, nostack));
    }
    out
}

#[target_feature(enable = "sse2")]
pub unsafe fn sse2_leaf(x: u32) -> u32 {
    let buf: [u32; 4] = [x; 4];
    buf[0]
}

unsafe extern "Rust" {
    pub fn ext_helper(x: u32) -> u32;
}

pub fn portable_add(x: u32) -> u32 {
    x.wrapping_add(1)
}

pub unsafe fn call_stubs(x: u32) -> u32 {
    let a = asm_leaf(x);
    let b = unsafe { ext_helper(a) };
    portable_add(b)
}
"#;
    let cli_fix = Capture::new(cli_source);
    let cli_out = cli_fix
        .command()
        .args([
            "--scope=crate",
            "--assume-stub=asm_leaf",
            "--assume-stub=sse2_leaf",
            "--assume-stub=Arch::assoc_asm",
            "--assume-stub=ext_helper",
            "--assume-stub=asm_leaf",
        ])
        .output()
        .expect("run --assume-stub crate capture");
    assert!(
        cli_out.status.success(),
        "expected --assume-stub crate capture to succeed:\n{}\n{}",
        stdout(&cli_out),
        stderr(&cli_out)
    );
    let manifest = cli_fix.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2);
    assert_eq!(
        manifest["configuration"]["assumed_stubs"],
        serde_json::json!(["Arch::assoc_asm", "asm_leaf", "ext_helper", "sse2_leaf"])
    );
    let selected_paths: Vec<&str> = manifest["selected"]
        .as_array()
        .expect("selected array")
        .iter()
        .map(|s| s["path"].as_str().unwrap())
        .collect();
    assert_eq!(selected_paths.len(), 2, "stubs must not appear in selected: {selected_paths:?}");
    assert!(
        selected_paths.contains(&"portable_add") && selected_paths.contains(&"call_stubs"),
        "{selected_paths:?}"
    );
    // Stubbed items and their skipped body-internal children must record
    // `selected: false` in `manifest.census` so receipt coverage accounting
    // classifies the crate as `[SCOPED]` rather than `[OK]`.
    let cli_census = manifest["census"].as_array().expect("census array");
    for stub_path in ["asm_leaf", "sse2_leaf", "Arch::assoc_asm", "ext_helper"] {
        let entry = cli_census
            .iter()
            .find(|c| c["path"].as_str() == Some(stub_path))
            .unwrap_or_else(|| panic!("missing census entry for {stub_path}: {cli_census:?}"));
        assert_eq!(
            entry["selected"].as_bool(),
            Some(false),
            "stubbed item {stub_path} must have census selected=false: {entry}"
        );
        assert_eq!(
            entry["required"].as_bool(),
            Some(true),
            "stubbed item {stub_path} must remain required=true: {entry}"
        );
    }
    let stub_anon_consts: Vec<&Value> = cli_census
        .iter()
        .filter(|c| {
            c["kind"].as_str() == Some("AnonConst")
                && c["path"].as_str().is_some_and(|p| p.starts_with("sse2_leaf::"))
        })
        .collect();
    assert!(!stub_anon_consts.is_empty(), "expected sse2_leaf body AnonConst in census");
    for ac in stub_anon_consts {
        assert_eq!(
            ac["selected"].as_bool(),
            Some(false),
            "skipped body-internal child of stub must have census selected=false: {ac}"
        );
    }
    for ok_path in ["portable_add", "call_stubs"] {
        let entry = cli_census
            .iter()
            .find(|c| c["path"].as_str() == Some(ok_path))
            .unwrap_or_else(|| panic!("missing census entry for {ok_path}"));
        assert_eq!(entry["selected"].as_bool(), Some(true), "{entry}");
    }
    let bodies = manifest["program"]["bodies"].as_array().expect("bodies array");
    assert_eq!(bodies.len(), 6, "expected 4 stubs + 2 portable bodies");
    let external_ids: Vec<&str> = bodies
        .iter()
        .filter(|b| b.get("is_external").and_then(Value::as_bool) == Some(true))
        .map(|b| {
            assert_eq!(b["blocks"].as_array().unwrap().len(), 0);
            b["identity"].as_str().unwrap()
        })
        .collect();
    assert_eq!(external_ids.len(), 4, "{external_ids:?}");
    let lean = cli_fix.lean_source();
    assert_eq!(lean.matches("isExternal := true").count(), 4, "{lean}");
    assert_eq!(lean.matches("isExternal := false").count(), 2, "{lean}");
    assert_eq!(lean.matches("basicBlocks := [],").count(), 4, "{lean}");
    compile_captured_lean_if_trusted_sources_present(&cli_fix.output.join("Captured.lean"));

    // 2. Positive HIR tool attribute `#[anneal::assume_stub(reason = "...")]`
    //    with `#![feature(register_tool)] #![register_tool(anneal)]`.
    let attr_source = br#"#![no_std]
#![feature(register_tool)]
#![register_tool(anneal)]

#[anneal::assume_stub(reason = "inline x86_64 assembly")]
pub fn asm_leaf(x: u32) -> u32 {
    let out: u32;
    unsafe {
        core::arch::asm!("mov {0:e}, {1:e}", out(reg) out, in(reg) x, options(pure, nomem, nostack));
    }
    out
}

#[anneal::assume_stub(reason = "avx2 target_feature leaf")]
#[target_feature(enable = "avx2")]
pub unsafe fn avx2_leaf(x: u32) -> u32 {
    x.wrapping_add(2)
}

unsafe extern "Rust" {
    #[anneal::assume_stub(reason = "external Rust helper")]
    pub fn rust_ext(x: u32) -> u32;
}

pub fn portable(x: u32) -> u32 {
    x.wrapping_add(3)
}
"#;
    let attr_fix = Capture::new(attr_source);
    let attr_out = attr_fix
        .command()
        .args(["--scope=crate", "--allow-unstable-feature=register_tool"])
        .output()
        .expect("run #[anneal::assume_stub] crate capture");
    assert!(
        attr_out.status.success(),
        "expected #[anneal::assume_stub] crate capture to succeed:\n{}\n{}",
        stdout(&attr_out),
        stderr(&attr_out)
    );
    let attr_manifest = attr_fix.manifest();
    assert_eq!(attr_manifest["program"]["mir_profile_version"], 2);
    assert_eq!(
        attr_manifest["configuration"]["assumed_stubs"],
        serde_json::json!(["asm_leaf", "avx2_leaf", "rust_ext"])
    );
    let attr_selected: Vec<&str> = attr_manifest["selected"]
        .as_array()
        .expect("selected array")
        .iter()
        .map(|s| s["path"].as_str().unwrap())
        .collect();
    assert_eq!(attr_selected, vec!["portable"]);
    let census = attr_manifest["census"].as_array().expect("census array");
    let stub_reasons: Vec<(&str, &str)> = census
        .iter()
        .filter_map(|item| {
            Some((item["path"].as_str()?, item.get("assumed_stub_reason")?.as_str()?))
        })
        .collect();
    assert!(
        stub_reasons.contains(&("asm_leaf", "inline x86_64 assembly"))
            && stub_reasons.contains(&("avx2_leaf", "avx2 target_feature leaf"))
            && stub_reasons.contains(&("rust_ext", "external Rust helper")),
        "{stub_reasons:?}"
    );
    let attr_lean = attr_fix.lean_source();
    assert_eq!(attr_lean.matches("isExternal := true").count(), 3, "{attr_lean}");
    assert_eq!(attr_lean.matches("isExternal := false").count(), 1, "{attr_lean}");
    compile_captured_lean_if_trusted_sources_present(&attr_fix.output.join("Captured.lean"));

    // 3. Negative fail-closed cases.
    let negative_cases: &[(&str, &[u8], &[&str], &[&str])] = &[
        (
            "unstubbed_inline_asm",
            br#"#![no_std]
pub fn asm_leaf(x: u32) -> u32 {
    let out: u32;
    unsafe { core::arch::asm!("mov {0:e}, {1:e}", out(reg) out, in(reg) x); }
    out
}
pub fn portable(x: u32) -> u32 { x }
"#,
            &["--scope=crate"],
            &["InlineAsm", "unsupported terminator"],
        ),
        (
            "unstubbed_target_feature",
            br#"#![no_std]
pub struct Leaf;
impl Leaf {
    #[target_feature(enable = "sse2")]
    pub unsafe fn sse2_leaf(x: u32) -> u32 { x }
}
pub fn portable(x: u32) -> u32 { x }
"#,
            &["--scope=crate"],
            &["target-feature"],
        ),
        (
            "unstubbed_foreign_mod",
            br#"#![no_std]
unsafe extern "C" {
    pub fn c_helper(x: u32) -> u32;
}
pub fn portable(x: u32) -> u32 { x }
"#,
            &["--scope=crate"],
            &["ForeignMod"],
        ),
        (
            "partially_stubbed_foreign_mod",
            br#"#![no_std]
unsafe extern "C" {
    pub fn c_one(x: u32) -> u32;
    pub fn c_two(x: u32) -> u32;
}
pub fn portable(x: u32) -> u32 { x }
"#,
            &["--scope=crate", "--assume-stub=c_one"],
            &["unstubbed ForeignMod"],
        ),
        (
            "foreign_mod_with_link_attr_stays_refused",
            br#"#![no_std]
#[link(name = "c")]
unsafe extern "C" {
    pub fn c_helper(x: u32) -> u32;
}
pub fn portable(x: u32) -> u32 { x }
"#,
            &["--scope=crate", "--assume-stub=c_helper"],
            &["ForeignMod", "link", "native"],
        ),
        (
            "empty_reason_in_attr",
            br#"#![no_std]
#![feature(register_tool)]
#![register_tool(anneal)]
#[anneal::assume_stub(reason = "   ")]
pub fn leaf(x: u32) -> u32 { x }
"#,
            &["--scope=crate", "--allow-unstable-feature=register_tool"],
            &["non-empty `reason"],
        ),
        (
            "missing_reason_in_attr",
            br#"#![no_std]
#![feature(register_tool)]
#![register_tool(anneal)]
#[anneal::assume_stub]
pub fn leaf(x: u32) -> u32 { x }
"#,
            &["--scope=crate", "--allow-unstable-feature=register_tool"],
            &["requires a non-empty `reason"],
        ),
        (
            "unmatched_cli_assume_stub",
            br#"#![no_std]
pub fn portable(x: u32) -> u32 { x }
"#,
            &["--scope=crate", "--assume-stub=does_not_exist"],
            &["matched zero stubbable items"],
        ),
        (
            "cli_assume_stub_on_struct_refused",
            br#"#![no_std]
pub struct NotCallable(pub u32);
pub fn portable(x: u32) -> u32 { x }
"#,
            &["--scope=crate", "--assume-stub=NotCallable"],
            &["only on `Fn`, `AssocFn`"],
        ),
        (
            "stub_with_unsupported_signature_type",
            br#"#![no_std]
pub fn bad_sig(x: &'static dyn Send) -> &'static dyn Send { x }
pub fn portable(x: u32) -> u32 { x }
"#,
            &["--scope=crate", "--assume-stub=bad_sig"],
            &["unsupported", "dyn ["],
        ),
        (
            "stub_generic_fn_refused",
            br#"#![no_std]
pub fn gen_stub<T>(x: T) -> T { x }
pub fn portable(x: u32) -> u32 { x }
"#,
            &["--scope=crate", "--assume-stub=gen_stub"],
            &["generic functions"],
        ),
        (
            "stub_unmodeled_no_mangle_attr_refused",
            br#"#![no_std]
#[unsafe(no_mangle)]
pub fn exported_stub(x: u32) -> u32 { x }
pub fn portable(x: u32) -> u32 { x }
"#,
            &["--scope=crate", "--assume-stub=exported_stub"],
            &["unmodeled", "NO_MANGLE", "NoMangle"],
        ),
        (
            "global_asm_stays_refused",
            br#"#![no_std]
core::arch::global_asm!("nop");
pub fn portable(x: u32) -> u32 { x }
"#,
            &["--scope=crate"],
            &["GlobalAsm"],
        ),
        (
            "unwinding_extern_c_stub_rejected",
            br#"#![no_std]
unsafe extern "C-unwind" {
    pub fn c_helper(x: u32) -> u32;
}
pub fn portable(x: u32) -> u32 { x }
"#,
            &["--scope=crate", "--assume-stub=c_helper"],
            &["unsupported", "ABI"],
        ),
        (
            "unsafe_signature_anon_const_on_stub_rejected",
            br#"#![no_std]
pub fn stub_with_unsafe_sig(a: [u8; { unsafe { 1 } }]) -> u8 { a[0] }
pub fn portable(x: u32) -> u32 { x }
"#,
            &["--scope=crate", "--assume-stub=stub_with_unsafe_sig"],
            &["unsafe", "AnonConst"],
        ),
        (
            "selected_unit_stub_root_rejected",
            br#"#![no_std]
pub fn asm_leaf(x: u32) -> u32 { x }
"#,
            &["--select=asm_leaf", "--assume-stub=asm_leaf"],
            &["stubbed items cannot be selected"],
        ),
        (
            "selected_unit_instantiate_stubbed_trait_impl_rejected",
            br#"#![no_std]
pub trait Op {
    fn run(x: u32) -> u32;
}
pub struct S;
impl Op for S {
    fn run(x: u32) -> u32 { x }
}
"#,
            &["--instantiate", r#"{"path":"Op::run","args":["S"]}"#, "--assume-stub=<S as Op>::run"],
            &["stubbed items cannot be instantiated"],
        ),
        (
            "selected_unit_instantiate_stubbed_lifetime_fn_rejected",
            br#"#![no_std]
pub fn id_ref<'a>(x: &'a u32) -> &'a u32 { x }
"#,
            &["--instantiate", r#"{"path":"id_ref","args":[]}"#, "--assume-stub=id_ref"],
            &["stubbed items cannot be instantiated"],
        ),
        (
            "attr_assume_stub_control_or_bidi_char_rejected",
            b"#![no_std]\n#![feature(register_tool)]\n#![register_tool(anneal)]\n#[anneal::assume_stub(reason = \"bad\\u{202e}reason\")]\npub fn bad_reason(x: u32) -> u32 { x }\n",
            &["--scope=crate", "--allow-unstable-feature=register_tool"],
            &["control or formatting characters"],
        ),
    ];
    for &(label, src, flags, needles) in negative_cases {
        let fix = Capture::new(src);
        let out = fix.command().args(flags).output().unwrap();
        assert_eq!(
            out.status.code(),
            Some(1),
            "expected {label} to fail closed:\n{}\n{}",
            stdout(&out),
            stderr(&out)
        );
        let body = status(&out);
        assert_eq!(body["status"], "unsupported", "{label}: {body}");
        let body_str = body.to_string();
        assert!(
            needles.iter().any(|n| body_str.contains(n)),
            "{label}: expected one of {needles:?} in {body}"
        );
        fix.assert_no_capture_artifacts();
    }
}

pub(crate) fn run_assume_stub_scan_skips_synthetic_opaque_lifetime_def_ids_without_hir_id() {
    // RPIT returning an opaque type capturing a lifetime synthesizes a
    // `DefKind::LifetimeParam` (`{opaque#0}::'a`) that has no `HirId`.
    // `build_stub_index` iterates `tcx.iter_local_def_id()` and must not ICE
    // when scanning crates that contain such synthetic `DefId`s (e.g.,
    // `zerocopy` and `core`).
    let fix = Capture::new(
        br#"#![no_std]
pub trait Marker {}
impl Marker for &u32 {}

pub fn opaque_with_lifetime<'a>(x: &'a u32) -> impl Marker + 'a {
    x
}

pub fn selected_portable(x: u32) -> u32 {
    x.wrapping_add(1)
}
"#,
    );
    let out = fix.command().arg("--select=selected_portable").output().unwrap();
    assert_eq!(
        out.status.code(),
        Some(0),
        "capture panicked or failed on crate with RPIT opaque lifetime:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    assert_eq!(status(&out)["status"], "captured");
}

pub(crate) fn run_assume_stub_late_bound_regions_in_vec_and_option_box_do_not_ice() {
    // Late-bound lifetime parameters inside `Option<&'a u32>`, `Vec<&'a u32>`,
    // and `Option<Box<&'a u32>>` trigger `tcx.layout_of` during `extract::ty`;
    // `extract_stub_body` must instantiate bound regions with `ReErased` so
    // admitted signatures (`Option<&'a u32>`) capture cleanly and unmodeled
    // nested-ref signatures (`Vec<&'a u32>`, `Option<Box<&'a u32>>`) fail
    // closed with `status == "unsupported"` rather than ICEing with escaping
    // bound vars.
    let ok_fix = Capture::new(
        br#"#![no_std]

pub fn stub_opt_ref<'a>(x: Option<&'a u32>) -> bool {
    x.is_some()
}

pub fn portable(x: u32) -> u32 {
    x.wrapping_add(1)
}
"#,
    );
    let ok_out =
        ok_fix.command().args(["--scope=crate", "--assume-stub=stub_opt_ref"]).output().unwrap();
    assert_eq!(
        ok_out.status.code(),
        Some(0),
        "stubbing late-bound Option<&'a u32> failed:\n{}\n{}",
        stdout(&ok_out),
        stderr(&ok_out)
    );
    let ok_manifest = ok_fix.manifest();
    assert_eq!(ok_manifest["configuration"]["assumed_stubs"], serde_json::json!(["stub_opt_ref"]));
    compile_captured_lean_if_trusted_sources_present(&ok_fix.output.join("Captured.lean"));

    let neg_fix = Capture::new(
        br#"#![no_std]
extern crate alloc;

pub fn stub_vec_ref<'a>(v: alloc::vec::Vec<&'a u32>) -> usize {
    v.len()
}

pub fn stub_opt_box_ref<'a>(x: Option<alloc::boxed::Box<&'a u32>>) -> bool {
    x.is_some()
}

pub fn portable(x: u32) -> u32 {
    x.wrapping_add(1)
}
"#,
    );
    let neg_out = neg_fix
        .command()
        .args(["--scope=crate", "--assume-stub=stub_vec_ref", "--assume-stub=stub_opt_box_ref"])
        .output()
        .unwrap();
    assert_eq!(
        neg_out.status.code(),
        Some(1),
        "expected fail-closed unsupported (exit 1, zero ICE) on Vec<&'a u32> / Option<Box<&'a u32>>:\n{}\n{}",
        stdout(&neg_out),
        stderr(&neg_out)
    );
    let body = status(&neg_out);
    assert_eq!(body["status"], "unsupported", "{body}");
    let body_str = body.to_string();
    assert!(
        body_str.contains("stub_vec_ref")
            && body_str.contains("stub_opt_box_ref")
            && body_str.contains("outside the Profile v2 type fragment"),
        "{body}"
    );
    neg_fix.assert_no_capture_artifacts();
}

pub(crate) fn run_assume_stub_cli_resolves_fn_despite_same_path_type_or_mod_siblings() {
    // Rust separates type/module and value namespaces, so `struct Foo {}`,
    // `mod bar {}`, and `enum Baz {}` share the exact `tcx.def_path_str` with
    // sibling functions `fn Foo`, `fn bar`, and `fn Baz`. `--assume-stub` must
    // resolve to the stubbable value-namespace function rather than failing on
    // the type/module sibling, while still failing closed on a path that names
    // only a non-callable item (`OnlyStruct`).
    let ok_fix = Capture::new(
        br#"#![no_std]
#![allow(non_snake_case)]

pub struct Foo {
    pub v: u32,
}
pub fn Foo(x: u32) -> u32 {
    unsafe { core::arch::asm!("nop"); }
    x
}

pub mod bar {}
pub fn bar(x: u32) -> u32 {
    unsafe { core::arch::asm!("nop"); }
    x
}

pub enum Baz {
    A,
}
pub fn Baz(x: u32) -> u32 {
    unsafe { core::arch::asm!("nop"); }
    x
}

pub struct OnlyStruct {
    pub x: u32,
}

pub fn portable(x: u32) -> u32 {
    Foo(x).wrapping_add(bar(x)).wrapping_add(Baz(x))
}
"#,
    );
    let ok_out = ok_fix
        .command()
        .args(["--scope=crate", "--assume-stub=Foo", "--assume-stub=bar", "--assume-stub=Baz"])
        .output()
        .unwrap();
    assert_eq!(
        ok_out.status.code(),
        Some(0),
        "expected namespace-colliding --assume-stub paths to resolve to functions:\n{}\n{}",
        stdout(&ok_out),
        stderr(&ok_out)
    );
    let manifest = ok_fix.manifest();
    assert_eq!(
        manifest["configuration"]["assumed_stubs"],
        serde_json::json!(["Baz", "Foo", "bar"])
    );
    let census = manifest["census"].as_array().unwrap();
    for stub_name in ["Foo", "bar", "Baz"] {
        let fn_entry = census
            .iter()
            .find(|c| c["path"] == stub_name && c["kind"] == "Fn")
            .unwrap_or_else(|| panic!("missing Fn census entry for {stub_name}: {census:?}"));
        assert_eq!(fn_entry["selected"], false, "{fn_entry}");
        assert_eq!(fn_entry["assumed_stub_reason"], "--assume-stub", "{fn_entry}");
    }

    let neg_fix = Capture::new(
        br#"#![no_std]
pub struct OnlyStruct {
    pub x: u32,
}
pub fn portable(x: u32) -> u32 {
    x
}
"#,
    );
    let neg_out =
        neg_fix.command().args(["--scope=crate", "--assume-stub=OnlyStruct"]).output().unwrap();
    assert_eq!(neg_out.status.code(), Some(1), "expected --assume-stub=OnlyStruct to fail closed");
    let neg_body = status(&neg_out);
    assert_eq!(neg_body["status"], "unsupported", "{neg_body}");
    assert!(neg_body.to_string().contains("not Struct"), "{neg_body}");
    neg_fix.assert_no_capture_artifacts();
}

pub(crate) fn run_assume_stub_emits_schema_v5_external_stub_body() {
    let fix = Capture::new(
        br#"#![no_std]
pub unsafe fn ext_leaf(x: u32) -> u32 {
    let out: u32;
    unsafe {
        core::arch::asm!("mov {0:e}, {1:e}", out(reg) out, in(reg) x, options(pure, nomem, nostack));
    }
    out
}
pub fn portable_id(x: u32) -> u32 {
    x
}
"#,
    );
    let out = fix
        .command()
        .args(["--scope=crate", "--assume-stub=ext_leaf"])
        .output()
        .expect("run assume_stub schema v5 capture");
    assert!(
        out.status.success(),
        "expected assume_stub schema v5 capture to succeed:\n{}\n{}",
        stdout(&out),
        stderr(&out),
    );
    let manifest = fix.manifest();
    assert_eq!(manifest["schema_version"], 5);
    let bodies = manifest["program"]["bodies"].as_array().expect("program.bodies array");

    let expected_stub = serde_json::json!({
        "arg_count": 1,
        "is_unsafe": true,
        "local_tys": [
            {"kind": "int", "width": "i32", "signed": false},
            {"kind": "int", "width": "i32", "signed": false}
        ],
        "blocks": [],
        "identity": "rust-path-v1::ext_leaf",
        "is_external": true
    });
    let emitted_stub = bodies
        .iter()
        .find(|b| b["identity"] == "rust-path-v1::ext_leaf")
        .unwrap_or_else(|| panic!("missing stub body in capture.json: {bodies:?}"));
    assert_eq!(emitted_stub, &expected_stub, "unexpected external stub body JSON");

    let emitted_non_stub = bodies
        .iter()
        .find(|b| b["identity"] == "rust-path-v1::portable_id")
        .unwrap_or_else(|| panic!("missing portable_id body in capture.json: {bodies:?}"));
    assert!(
        emitted_non_stub.get("is_external").is_none(),
        "non-stub body must omit `is_external`: {emitted_non_stub}",
    );
    assert!(
        !emitted_non_stub["blocks"].as_array().unwrap().is_empty(),
        "non-stub body must have non-empty blocks: {emitted_non_stub}",
    );
}

const PAGE_HANDLE: &[u8] = br#"#![no_std]
extern crate alloc;
use alloc::sync::Arc;

pub struct PageImpl { mem: Arc<[u8]>, page_number: u32 }
impl PageImpl {
    pub fn memory(&self) -> &[u8] { &self.mem }
    pub fn number(&self) -> u32 { self.page_number }
}
pub fn is_leaf(page: &PageImpl) -> bool { page.memory()[0] == 1 }
pub fn forward(page: PageImpl) -> PageImpl { page }
pub fn call_number(page: &PageImpl) -> u32 { page.number() }
pub fn destroy(_: PageImpl) {}
pub fn raw(page: &PageImpl) -> *const PageImpl { page }
pub fn auxiliary(x: u32) -> u32 { x }
pub fn mixed(page: &PageImpl, x: u32) -> bool { auxiliary(x) != 0 && is_leaf(page) }
"#;

#[test]
fn opaque_stub_handle_keeps_nominal_layout_for_calls_and_moves() {
    let fix = Capture::new(PAGE_HANDLE);
    let out = fix
        .command()
        .args(["--select=is_leaf", "--select=forward", "--assume-stub=PageImpl::memory"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fix.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    let body = |name: &str| {
        bodies.iter().find(|b| b["identity"] == format!("rust-path-v1::{name}")).unwrap()
    };
    let handle = &body("forward")["local_tys"][1];
    assert_eq!(handle["kind"], "opaque_handle");
    assert!(handle["id"].is_u64());
    assert_eq!(handle["size"], 24);
    assert_eq!(handle["align_log2"], 3);
    assert_eq!(handle["field_offsets"], serde_json::json!([]));
    assert_eq!(&body("forward")["local_tys"][0], handle);
    assert_eq!(body("PageImpl::memory")["is_external"], true);
    for name in ["is_leaf", "PageImpl::memory"] {
        let arg = &body(name)["local_tys"][1];
        assert_eq!(arg["kind"], "ref");
        assert_eq!(&arg["pointee"], handle);
    }
    assert!(fix.lean_source().contains("Trusted.MirAst.MirTy.opaqueHandle"));
    compile_captured_lean_if_trusted_sources_present(&fix.output.join("Captured.lean"));
}

#[test]
fn opaque_stub_handle_preserves_supported_by_value_fields() {
    // A panic location can be moved in an immediate aggregate. Passing
    // only the value to a stub never requires a codec for the struct.
    let fix = Capture::new(
        br#"#![no_std]
        pub struct Page { pub loc: &'static core::panic::Location<'static>, pub n: u32 }
        pub fn consume(_: Page) {}
        pub fn selected(x: Page) -> u32 {
            let n = x.n;
            consume(x);
            n
        }"#,
    );
    let out = fix.command().args(["--select=selected", "--assume-stub=consume"]).output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let lean = fix.lean_source();
    assert!(lean.contains("MirTy.opaquePanicLocation"), "{lean}");
    assert!(!lean.contains("MirTy.opaqueHandle"), "{lean}");
}

#[test]
fn opaque_stub_handle_checks_storage_in_recursive_values() {
    // The caller moves a value, but its children store copies of Page.
    let src = br#"#![no_std]
        extern crate alloc;
        pub struct Page {
            pub children: alloc::vec::Vec<Page>,
            pub loc: &'static core::panic::Location<'static>,
        }
        pub fn consume(_: Page) {}
        pub fn forward(x: Page) -> Page { x }
        pub fn give(x: Page) { consume(x) }
        pub fn inspect(x: Page) -> &'static core::panic::Location<'static> {
            let loc = x.loc;
            consume(x);
            loc
        }"#;
    let stub = "--assume-stub=consume";
    let fix = Capture::new(src);
    let out = fix.command().args(["--select=forward", "--select=give", stub]).output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    assert!(fix.lean_source().contains("MirTy.opaqueHandle"));

    let bad = Capture::new(src);
    let out = bad.command().args(["--select=inspect", stub]).output().unwrap();
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    assert!(status(&out).to_string().contains("field 1 projection on OpaqueHandle"));
    bad.assert_no_capture_artifacts();
}

#[test]
fn opaque_stub_handle_does_not_depend_on_field_order() {
    let stub = "--assume-stub=PageImpl::memory";
    for (fields, size) in [
        ("cached: Option<&'static [u8]>, mem: Arc<[u8]>", 40),
        ("mem: Arc<[u8]>, cached: Option<&'static [u8]>", 40),
        ("children: alloc::vec::Vec<PageImpl>, mem: Arc<[u8]>", 48),
        ("mem: Arc<[u8]>, children: alloc::vec::Vec<PageImpl>", 48),
        ("mem: core::ops::RangeFrom<usize>, cached: usize", 24),
        ("mem: alloc::vec::Vec<&'static core::panic::Location<'static>>, cached: usize", 40),
        ("mem: &'static core::panic::Location<'static>, cached: usize", 24),
        ("mem: alloc::vec::Vec<u8>, cached: &'static [u8]", 48),
    ] {
        let src = std::str::from_utf8(PAGE_HANDLE)
            .unwrap()
            .replace("mem: Arc<[u8]>", fields)
            .replace("{ &self.mem }", "{ &[1] }");
        let fix = Capture::new(src.as_bytes());
        let out =
            fix.command().args(["--select=is_leaf", "--select=forward", stub]).output().unwrap();
        assert!(out.status.success(), "{fields}: {}\n{}", stdout(&out), stderr(&out));
        let manifest = fix.manifest();
        let body = manifest["program"]["bodies"]
            .as_array()
            .unwrap()
            .iter()
            .find(|b| b["identity"] == "rust-path-v1::forward")
            .unwrap();
        let handle = &body["local_tys"][1];
        assert_eq!(handle["kind"], "opaque_handle");
        assert_eq!(handle["size"], size);
        assert_eq!(&body["local_tys"][0], handle);

        let bad = Capture::new(src.as_bytes());
        let out = bad.command().args(["--select=PageImpl::number", stub]).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{out:?}");
        assert!(status(&out).to_string().contains("field 2 projection on OpaqueHandle"));
        bad.assert_no_capture_artifacts();
    }
}

#[test]
fn opaque_stub_handle_requires_a_matching_stub_and_forbids_inspection() {
    let stub = "--assume-stub=PageImpl::memory";
    for (root, flags, reason) in [
        ("PageImpl::number", vec![stub], "field 1 projection on OpaqueHandle"),
        ("call_number", vec![stub], "field 1 projection on OpaqueHandle"),
        ("destroy", vec![stub], "Drop of an opaque stub handle"),
        ("raw", vec![stub], "unsupported type: alloc::sync::Arc"),
        ("is_leaf", vec![], "unsupported type: alloc::sync::Arc"),
        ("is_leaf", vec!["--concurrent", stub], "unsupported type: alloc::sync::Arc"),
        ("is_leaf", vec!["--assume-stub=auxiliary"], "unsupported type: alloc::sync::Arc"),
    ] {
        let fix = Capture::new(PAGE_HANDLE);
        let out = fix.command().args(["--select", root]).args(&flags).output().unwrap();
        assert!(!out.status.success(), "{root} {flags:?}: {}", stdout(&out));
        let env = status(&out);
        assert_eq!(env["status"], "unsupported", "{root} {flags:?}: {env}");
        assert!(env["unsupported"].to_string().contains(reason), "{root} {flags:?}: {env}");
        fix.assert_no_capture_artifacts();
    }
}

#[test]
fn shared_byte_reader_keeps_the_entire_receiver_abstract() {
    for flags in [&[][..], &["--experimental-tree-borrows"][..]] {
        let fix = Capture::new(PAGE_HANDLE);
        let stub = "--assume-stub=PageImpl::memory";
        let out = fix.command().args(flags).args(["--select=is_leaf", stub]).output().unwrap();
        assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
        let manifest = fix.manifest();
        let bodies = manifest["program"]["bodies"].as_array().unwrap();
        assert_eq!(bodies.len(), 2);
        let handle = &bodies[0]["local_tys"][1]["pointee"];
        assert_eq!(handle["kind"], "opaque_handle");
        assert_eq!(handle["size"], 24);
        assert_eq!(bodies[1]["local_tys"][1]["pointee"], *handle);
        assert_eq!(bodies[1]["is_external"], true);
        assert!(!fix.lean_source().contains("arcAsBytes"));

        let fix = Capture::new(PAGE_HANDLE);
        let out = fix
            .command()
            .args(flags)
            .args(["--select=is_leaf", "--select=PageImpl::number", stub])
            .output()
            .unwrap();
        assert_refused("field access", &fix, &out, "field 1 projection on OpaqueHandle");
    }
}

const LEASE: &[u8] = br#"#![no_std]
extern crate alloc;
use alloc::sync::Arc;
use alloc::vec::Vec;
use core::sync::atomic::AtomicUsize;
pub struct Lease<'a> { data: Vec<u8>, cache: Arc<AtomicUsize>, id: u32, slot: &'a u32 }

pub fn allocate() -> Result<Lease<'static>, u32> { Err(1) }
pub fn memory<'a>(p: &'a mut Lease<'_>) -> &'a mut [u8] { &mut p.data }
pub fn build() -> Result<Lease<'static>, u32> {
    let mut p = allocate()?;
    memory(&mut p)[0] = 7;
    Ok(p)
}
pub fn peek() -> Result<Lease<'static>, u32> {
    let mut p = allocate()?;
    memory(&mut p)[0] = 7;
    assert!(p.id == 2);
    Ok(p)
}
pub fn destroy() -> Result<(), u32> {
    let mut p = allocate()?;
    memory(&mut p)[0] = 7;
    Ok(())
}
pub fn leak(p: &mut Lease<'static>) -> *const Lease<'static> {
    memory(p)[0] = 7;
    p
}
"#;

#[test]
fn byte_lease_moves_through_result_without_exposing_private_fields() {
    for flags in [&[][..], &["--experimental-tree-borrows"][..]] {
        let capture = |name: &str, writer: bool| {
            let fix = Capture::new(LEASE);
            let mut cmd = fix.command();
            cmd.args(flags).args(["--panic=abort", "--select", name, "--assume-stub=allocate"]);
            if writer {
                cmd.arg("--assume-stub=memory");
            }
            let out = cmd.output().unwrap();
            (fix, out)
        };
        let (fix, out) = capture("build", true);
        assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
        let generated = fix.lean_source();
        assert!(generated.contains("MirTy.opaqueHandle"));
        assert!(generated.contains("CoreCallOp.tryBranchResult"));
        assert!(generated.contains("CoreCallOp.fromResidualResult"));
        for (name, reason) in [
            ("peek", "field 2 projection on OpaqueHandle"),
            ("destroy", "Drop of an opaque stub handle"),
            ("leak", "OpaqueHandle"),
        ] {
            let (fix, out) = capture(name, true);
            assert_refused(name, &fix, &out, reason);
        }
        let (fix, out) = capture("build", false);
        assert_refused("missing byte writer", &fix, &out, "Arc");
    }
}

#[test]
fn byte_lease_drop_requires_a_separate_consuming_contract() {
    for flags in [&[][..], &["--experimental-tree-borrows"][..]] {
        let capture = |name: &str, writer: bool, panic: &str| {
            let fix = Capture::new(LEASE);
            let mut cmd = fix.command();
            cmd.args(flags).args([
                panic,
                "--select",
                name,
                "--assume-stub=allocate",
                "--assume-stub=drop-glue::<Lease>",
            ]);
            if writer {
                cmd.arg("--assume-stub=memory");
            }
            let out = cmd.output().unwrap();
            (fix, out)
        };
        let (fix, out) = capture("destroy", true, "--panic=abort");
        assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
        let manifest = fix.manifest();
        assert_eq!(
            manifest["configuration"]["assumed_stubs"],
            serde_json::json!(["allocate", "drop-glue::<Lease>", "memory"])
        );
        let bodies = manifest["program"]["bodies"].as_array().unwrap();
        let drop = bodies
            .iter()
            .find(|b| b["identity"] == "rust-path-v1::drop-glue::<Lease>")
            .expect("explicit lease-drop body");
        assert_eq!(drop["is_external"], true);
        assert_eq!(drop["arg_count"], 1);
        assert_eq!(drop["local_tys"][0]["kind"], "unit");
        assert_eq!(drop["local_tys"][1]["kind"], "opaque_handle");
        assert!(drop["blocks"].as_array().unwrap().is_empty());

        let (fix, out) = capture("destroy", false, "--panic=abort");
        assert_refused("missing writer", &fix, &out, "requires an explicit byte access stub");
        let (fix, out) = capture("destroy", true, "--panic=unwind");
        assert_refused("unwind", &fix, &out, "sequential capture with panic=abort");
        let (fix, out) = capture("peek", true, "--panic=abort");
        assert_refused("peek", &fix, &out, "field 2 projection on OpaqueHandle");
    }
}

#[test]
fn opaque_writer_cannot_drop_its_concrete_fields() {
    // Both fields separately have modeled drop glue. The mixed lease
    // has no exposed fields and must use its own destructor contract.
    const SOURCE: &[u8] = br#"#![no_std]
extern crate alloc;
use alloc::vec::Vec;
pub struct Lease<'a> { data: Vec<u8>, slot: &'a u32 }
pub fn memory<'a>(p: &'a mut Lease<'_>) -> &'a mut [u8] { &mut p.data }
pub fn destroy(mut p: Lease<'_>) { memory(&mut p)[0] = 7; }
"#;
    for flags in [&[][..], &["--experimental-tree-borrows"][..]] {
        let capture = |contract: bool| {
            let fix = Capture::new(SOURCE);
            let mut cmd = fix.command();
            cmd.args(flags).args(["--panic=abort", "--select=destroy", "--assume-stub=memory"]);
            if contract {
                cmd.arg("--assume-stub=drop-glue::<Lease>");
            }
            let out = cmd.output().unwrap();
            (fix, out)
        };
        let (fix, out) = capture(false);
        assert_refused("no destructor", &fix, &out, "requires its unknown destructor");
        let (fix, out) = capture(true);
        assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
        let manifest = fix.manifest();
        let bodies = manifest["program"]["bodies"].as_array().unwrap();
        let id = bodies
            .iter()
            .position(|b| b["identity"] == "rust-path-v1::drop-glue::<Lease>")
            .expect("explicit destructor");
        assert!(bodies[0]["blocks"].as_array().unwrap().iter().any(|b| {
            let t = &b["terminator"];
            t["kind"] == "call" && t["callee"] == id
        }));
    }
}

#[test]
fn local_method_cannot_consume_a_snapshot_selector() {
    let fix = Capture::new(
        br#"#![no_std]
extern crate alloc;
use alloc::sync::Arc;
#[allow(non_camel_case_types)]
pub struct snapshot<T>(T);
impl snapshot<Arc<[u8]>> {
    pub fn bytes() -> u64 { 12 }
}
pub fn read() -> u64 { snapshot::<Arc<[u8]>>::bytes() }
"#,
    );
    let out = fix
        .command()
        .args([
            "--panic=abort",
            "--select",
            "read",
            "--assume-stub",
            "snapshot::<alloc::sync::Arc<[u8]>>::bytes",
        ])
        .output()
        .unwrap();
    assert_refused("snapshot collision", &fix, &out, "reserved snapshot operation");
}

#[test]
fn snapshot_stubs_share_the_selected_program_vtables() {
    let fix = Capture::new(
        br#"#![no_std]
extern crate alloc;
use alloc::sync::Arc;
pub struct Page { bytes: Arc<[u8]>, number: u64 }
pub fn memory(p: &Page) -> &[u8] { &p.bytes }
pub fn snapshot(p: &Page) -> Arc<[u8]> { p.bytes.clone() }
pub fn read(p: Page) -> u8 { snapshot(&p)[0] }
pub trait Tag { fn tag(&self) -> u32; }
#[repr(C)]
pub struct Header { pub id: u32 }
impl Tag for Header { fn tag(&self) -> u32 { self.id } }
pub fn inspect(h: &Header) -> u32 {
    let d: &dyn Tag = h;
    d.tag()
}
"#,
    );
    let mut cmd = fix.command();
    cmd.args(["--panic=abort", "--select", "read", "--select", "inspect"]);
    for stub in [
        "memory",
        "snapshot",
        "drop-glue::<Page>",
        "snapshot::<alloc::sync::Arc<[u8]>>::bytes",
        "snapshot::<alloc::sync::Arc<[u8]>>::drop",
    ] {
        cmd.args(["--assume-stub", stub]);
    }
    let out = cmd.output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fix.manifest();
    let program = &manifest["program"];
    assert_eq!(program["vtables"].as_array().unwrap().len(), 1);
    assert!(program.to_string().contains("\"vtable_call\""));
    let mut snapshots = 0;
    for body in program["bodies"].as_array().unwrap() {
        assert_eq!(body["vtables"], program["vtables"]);
        if body["identity"].as_str().unwrap().starts_with("rust-path-v1::snapshot::<") {
            assert_eq!(body["is_external"], true);
            snapshots += 1;
        }
    }
    assert_eq!(snapshots, 2);
}

#[test]
fn byte_lease_snapshot_operations_require_individual_contracts() {
    const SOURCE: &[u8] = br#"#![no_std]
extern crate alloc;
use alloc::sync::Arc;
pub struct Page { bytes: Arc<[u8]>, number: u64 }
pub fn memory(p: &Page) -> &[u8] { &p.bytes }
pub fn snapshot(p: &Page) -> Arc<[u8]> { p.bytes.clone() }
pub fn read(p: Page) -> u8 {
    let old = memory(&p)[0];
    let s = snapshot(&p);
    let t = s.clone();
    old ^ t[0]
}
"#;
    let operations = [
        "snapshot::<alloc::sync::Arc<[u8]>>::clone",
        "snapshot::<alloc::sync::Arc<[u8]>>::bytes",
        "snapshot::<alloc::sync::Arc<[u8]>>::drop",
    ];
    for flags in [&[][..], &["--experimental-tree-borrows"][..]] {
        let capture = |omit: &str| {
            let fix = Capture::new(SOURCE);
            let mut cmd = fix.command();
            cmd.args(flags).args(["--panic=abort", "--select", "read"]);
            for stub in ["memory", "snapshot", "drop-glue::<Page>"].into_iter().chain(operations) {
                if stub != omit {
                    cmd.args(["--assume-stub", stub]);
                }
            }
            let out = cmd.output().unwrap();
            (fix, out)
        };
        let (fix, out) = capture("");
        assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
        let manifest = fix.manifest();
        let bodies = manifest["program"]["bodies"].as_array().unwrap();
        for op in operations {
            let id = format!("rust-path-v1::{op}");
            let stub = bodies.iter().find(|b| b["identity"] == id).unwrap();
            assert_eq!(stub["is_external"], true);
            assert_eq!(stub["arg_count"], 1);
            let (fix, out) = capture(op);
            assert_refused(op, &fix, &out, op);
        }
        let (fix, out) = capture("snapshot");
        assert_refused("no getter", &fix, &out, "explicit byte reader, Arc");
        let (fix, out) = capture("drop-glue::<Page>");
        assert_refused("no destructor", &fix, &out, "drop contract on the same lease");
    }
}

const RELEASE: &[u8] = br#"#![no_std]
extern crate alloc;
use alloc::{sync::Arc, vec::Vec};
use core::{marker::PhantomData, sync::atomic::AtomicU64};

pub struct Service(Arc<[u8]>);
pub struct Tracker { flags: AtomicU64, id: u64 }
pub struct Scoped<'a>(PhantomData<&'a ()>);
pub struct Updates<'a, K> {
    root: &'a mut u64,
    store: &'a Service,
    queue: &'a mut Vec<u64>,
    live: &'a Arc<Tracker>,
    key: PhantomData<K>,
    value: PhantomData<u8>,
    scope: Scoped<'a>,
}
pub fn release(store: &Service, page: u64, live: &Tracker, queue: &mut Vec<u64>) {}
pub fn forward(owner: &mut Updates<'_, u64>, page: u64) {
    release(owner.store, page, owner.live, owner.queue)
}
pub fn make<'a>(root: &'a mut u64, store: &'a Service, queue: &'a mut Vec<u64>,
    live: &'a Arc<Tracker>) -> Updates<'a, u64> {
    Updates { root, store, queue, live, key: PhantomData, value: PhantomData,
        scope: Scoped(PhantomData::default()) }
}
pub fn inspect(t: &Tracker) -> u64 { t.id }
pub fn extract(t: &Arc<Tracker>) -> &Tracker { t }
"#;

#[test]
fn transaction_handles_bind_the_data_layout_and_forbid_inspection() {
    for flags in [&[][..], &["--experimental-tree-borrows"][..]] {
        let stub = "--assume-stub=release";
        let fix = Capture::new(RELEASE);
        let out = fix
            .command()
            .args(flags)
            .args(["--select=forward", "--select=make", stub])
            .output()
            .unwrap();
        assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
        let manifest = fix.manifest();
        let bodies = manifest["program"]["bodies"].as_array().unwrap();
        assert_eq!(bodies.len(), 3);
        assert_eq!(bodies[2]["is_external"], true);
        let target = &bodies[2]["local_tys"][3]["pointee"];
        assert_eq!(target["kind"], "opaque_handle");
        assert_eq!(target["size"], 16);
        let arc = &bodies[1]["local_tys"][4]["pointee"];
        assert_eq!(arc["layout"]["size"], 8);
        assert_eq!(arc["lean_id"], (6_u64 << 32) + target["id"].as_u64().unwrap());
        assert_eq!(arc["fields"][0]["pointee"]["len"], 32);
        let generated = fix.lean_source();
        assert!(generated.contains("CoreCallOp.arcServiceRef"));
        assert!(generated.contains("CoreCallOp.defaultVal Trusted.MirAst.MirTy.unit"));
        for (name, reason) in [
            ("inspect", "field 1 projection on OpaqueHandle"),
            ("extract", "unsupported transaction loan or receiver"),
            ("make", "requires a matching external declaration"),
        ] {
            let fix = Capture::new(RELEASE);
            let out = fix.command().args(flags).args(["--select", name, stub]).output().unwrap();
            assert_refused(name, &fix, &out, reason);
        }
    }
}

/// `bodyUsesRawPtrTb` in `Trusted.MirSemantics.State` does not count the raw
/// pointer in the `Arc` of a transaction. No unsafe code gets at it: a program
/// can have no raw pointer to this `Arc`, no other one next to a transaction,
/// and no `transmute` of a reference to the `Arc`.
#[test]
fn unsafe_code_cannot_reach_into_the_arc_of_a_transaction() {
    let pointee = ["unsupported type: alloc::sync::Arc<Tracker", "unexpected Arc<[u8]> layout"];
    let next_to = ["body mixes reference and raw-pointer locals", "body mixes Vec/Box heap-handle"];
    let cast = ["unsupported cast Transmute from Ref"; 2];
    for (name, source, reasons) in [
        ("borrow", "(t: &mut Updates<u64>) -> usize { (&raw const *t.live).addr() }", pointee),
        ("point", "(p: *const Arc<Tracker>) -> usize { p.addr() }", pointee),
        // A raw pointer in a queue or tracker slot is still a raw
        // pointer. Use an empty body to isolate the type check.
        (
            "queue_slot",
            "(_: QueueSlot) {}
            pub struct QueueSlot(u64, u64, u64, *const Arc<Tracker>);",
            pointee,
        ),
        (
            "tracker_slot",
            "(_: TrackerSlot) {}
            pub struct TrackerSlot(u64, u64, u64, u64, u64, *mut Arc<Tracker>);",
            pointee,
        ),
        ("owned", "(p: Arc<Tracker>) -> Arc<Tracker> { p }", pointee),
        ("peek", "(t: &mut Updates<u64>, p: *const u64) -> bool { p.is_null() }", next_to),
        (
            "call",
            "(t: &mut Updates<u64>) -> bool { peek(t, core::ptr::null()) }
            fn peek(t: &mut Updates<u64>, p: *const u64) -> bool { p.is_null() }",
            ["unsupported transaction loan or receiver"; 2],
        ),
        (
            "convert",
            "(t: &mut Updates<u64>) -> u64 {
                **unsafe { core::mem::transmute::<&Arc<Tracker>, &&u64>(t.live) }
            }",
            cast,
        ),
    ] {
        let source = [RELEASE, format!("pub fn {name}{source}\n").as_bytes()].concat();
        for (flags, reason) in [&[][..], &["--experimental-tree-borrows"]].into_iter().zip(reasons)
        {
            let fix = Capture::new(&source);
            let mut command = fix.command();
            command.args(flags).args(["--select=forward", "--select", name]);
            let out = command.arg("--assume-stub=release").output().unwrap();
            assert_refused(name, &fix, &out, reason);
        }
    }
}

#[test]
fn child_chain_keeps_each_callback_and_rejects_other_adapters() {
    let body = r#"
pub struct Store(Arc<[u8]>);
impl Store {
    pub fn bytes(&self) -> &[u8] { &self.0 }
}
#[derive(Clone, Copy)]
pub struct Page { region: u32, index: u32, order: u8 }
pub struct View<'a>(&'a Store, usize, Option<usize>);
impl View<'_> {
    fn page(&self, i: usize) -> Page {
        Page { region: self.1 as u32, index: i as u32, order: 0 }
    }
}
pub fn selected(owner: &mut Updates<'_, u64>, v: Store,
                replacement: Vec<(Page, Vec<u8>)>) -> usize {
    release(owner.store, 0, owner.live, owner.queue);
    let view = View(&v, v.bytes().len(), None);
    let keep = |i: usize| (view.page(i), 1u128, None);
    let children = (0..2).map(&keep)
        .chain(replacement.iter().map(|(p, k)| (*p, 7u128, Some(k.as_slice()))))
        .chain((4..6).map(&keep));
    let mut n = 0;
    for _ in children { n += 1; }
    n
}
"#;
    for flags in [&[][..], &["--experimental-tree-borrows"][..]] {
        let capture = |src: &str| {
            let fixture = Capture::new(&[RELEASE, src.as_bytes()].concat());
            let out = fixture
                .selected_command()
                .args(flags)
                .args([
                    "--panic=abort",
                    "--assume-stub=release",
                    "--assume-stub=Store::bytes",
                    "--assume-stub=drop-glue::<Store>",
                ])
                .output()
                .unwrap();
            (fixture, out)
        };
        let (fixture, out) = capture(body);
        assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
        let manifest = fixture.manifest();
        let bodies = manifest["program"]["bodies"].as_array().unwrap();
        let next = bodies[0]["blocks"]
            .as_array()
            .unwrap()
            .iter()
            .map(|block| &block["terminator"])
            .find(|call| call["via"]["kind"] == "chain_next")
            .expect("Chain::next");
        for (i, target) in [&next["callee"], &next["via"]["inserted"]].into_iter().enumerate() {
            let callback = &bodies[target.as_u64().unwrap() as usize];
            assert_eq!(callback["identity"], format!("rust-path-v1::selected::{{closure#{i}}}"));
            assert!(!callback["blocks"].as_array().unwrap().is_empty());
        }
        let lean = fixture.lean_source();
        for (op, count) in
            [("CoreCallOp.iterChain", 2), ("CoreCallOp.sliceMap", 3), ("CallVia.chainNext", 1)]
        {
            assert_eq!(lean.matches(op).count(), count, "{flags:?} {op}");
        }
        let escape = "borrowed index mapper escapes Map -> sum or extend";
        for (from, to, reason) in [
            ("(4..6).map(&keep)", "(4..6).map(|i| keep(i))", escape),
            (".chain((4..6).map(&keep))", "", escape),
            ("for _ in children", "for _ in children.rev()", escape),
            ("7u128", "view.1 as u128", "closure value escapes into a call"),
        ] {
            let reason =
                if flags.is_empty() { reason } else { "holds a closure inside another type" };
            let (fixture, out) = capture(&body.replace(from, to));
            assert_unsupported_reason(&format!("{flags:?} {from} -> {to}"), &fixture, &out, reason);
        }
    }
}

#[test]
fn shared_arc_read_rejects_an_external_callee_in_the_call_graph() {
    // The concrete byte Arc now lowers under Tree Borrows. Its backing
    // allocation is protected by the read-only call graph restriction.
    // An external method has no body on which to establish that restriction.
    let fix = Capture::new(PAGE_HANDLE);
    let out = fix
        .command()
        .args(["--select=mixed", "--assume-stub=auxiliary", "--experimental-tree-borrows"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let env = status(&out);
    assert_eq!(env["status"], "unsupported");
    assert!(
        env["diagnostics"].to_string().contains(
            "combines Arc<[u8]> with a potentially writable or raw alias in its call graph"
        ),
        "{env}"
    );
    fix.assert_no_capture_artifacts();
}

#[test]
fn selected_call_to_generic_assume_stub_is_refused() {
    let attr_src = br#"#![feature(register_tool)]
#![register_tool(anneal)]
#[anneal::assume_stub(reason = "generic stub")]
fn stub_id<T: Copy>(x: T) -> T {
    x
}
pub fn caller(x: u32) -> u32 {
    stub_id(x)
}
"#;
    let attr_fix = Capture::new(attr_src);
    let attr_out = attr_fix
        .command()
        .args(["--select=caller", "--allow-unstable-feature=register_tool"])
        .output()
        .expect("refuse call to generic #[anneal::assume_stub]");
    assert_ne!(
        attr_out.status.code(),
        Some(0),
        "expected call to generic #[anneal::assume_stub] to fail closed:\n{}\n{}",
        stdout(&attr_out),
        stderr(&attr_out),
    );
    let attr_env = status(&attr_out);
    assert_eq!(attr_env["status"], "unsupported", "{attr_env}");
    assert!(
        attr_env
            .to_string()
            .contains("calls to generic or instantiated stubbed items are unsupported"),
        "expected generic stub refusal diagnostic: {attr_env}",
    );
    attr_fix.assert_no_capture_artifacts();

    let cli_src = br#"
fn stub_id<T: Copy>(x: T) -> T {
    x
}
pub fn caller(x: u32) -> u32 {
    stub_id(x)
}
"#;
    let cli_fix = Capture::new(cli_src);
    let cli_out = cli_fix
        .command()
        .args(["--select=caller", "--assume-stub=stub_id"])
        .output()
        .expect("refuse call to generic --assume-stub");
    assert_ne!(
        cli_out.status.code(),
        Some(0),
        "expected call to generic --assume-stub to fail closed:\n{}\n{}",
        stdout(&cli_out),
        stderr(&cli_out),
    );
    let cli_env = status(&cli_out);
    assert_eq!(cli_env["status"], "unsupported", "{cli_env}");
    assert!(
        cli_env
            .to_string()
            .contains("calls to generic or instantiated stubbed items are unsupported"),
        "expected generic stub refusal diagnostic: {cli_env}",
    );
    cli_fix.assert_no_capture_artifacts();
}

#[test]
fn unused_stub_cannot_make_a_forwarded_handle_opaque() {
    let fixture = Capture::new(PAGE_HANDLE);
    let out = fixture
        .command()
        .args(["--select=forward", "--assume-stub=PageImpl::memory"])
        .output()
        .unwrap();
    assert_refused("unrelated stub", &fixture, &out, "requires a matching external declaration");
}

#[test]
fn direct_stub_call_cannot_erase_a_cpu_feature_requirement() {
    for scope in ["--select=selected", "--scope=crate"] {
        let fixture = Capture::new(
            br#"#![no_std]
#[target_feature(enable = "avx2")]
pub unsafe fn feature(x: u32) -> u32 { x }
pub unsafe fn selected(x: u32) -> u32 { unsafe { feature(x) } }
"#,
        );
        let out = fixture
            .command()
            .args([scope, "--panic=abort", "--assume-stub=feature"])
            .output()
            .unwrap();
        assert_refused("feature stub", &fixture, &out, "cannot erase a CPU feature requirement");
    }
}

/// The other modes do not record such a requirement either.
#[test]
fn a_feature_stub_is_refused_in_every_mode() {
    let source = r#"#![no_std]
#[target_feature(enable = "avx2")]
pub unsafe fn feature(x: u32) -> u32 { x }
pub unsafe fn selected(x: u32) -> u32 { unsafe { feature(x) } }
"#;
    for mode in ["--experimental-tree-borrows", "--concurrent"] {
        for scope in ["--select=selected", "--scope=crate"] {
            let capture = |source: &str| {
                let fixture = Capture::new(source.as_bytes());
                let args = [scope, mode, "--panic=abort", "--assume-stub=feature"];
                let out = fixture.command().args(args).output().unwrap();
                (fixture, out)
            };
            let (fixture, out) = capture(source);
            assert_refused(mode, &fixture, &out, "cannot erase a CPU feature requirement");
            // Without the attribute, the contract can be used.
            let (_fixture, out) =
                capture(&source.replace("#[target_feature(enable = \"avx2\")]", ""));
            assert!(out.status.success(), "{mode} {scope}: {} {}", stdout(&out), stderr(&out));
        }
    }
}

/// The compiler refuses `#[target_feature]` on `Drop::drop`, so a drop contract
/// cannot hide that a destructor needs a CPU feature.
#[test]
fn a_destructor_needs_no_cpu_feature() {
    let source = br#"
        pub struct Lease(u8);
        impl Drop for Lease {
            #[target_feature(enable = "avx2")]
            fn drop(&mut self) {}
        }
        pub fn read(lease: Lease) -> u8 { lease.0 }
    "#;
    let fixture = Capture::new(source);
    let out = fixture
        .command()
        .args(["--select=read", "--panic=abort", "--assume-stub=drop-glue::<Lease>"])
        .output()
        .unwrap();
    assert_eq!(status(&out)["status"], "compiler_failed", "{out:?}");
    let reason = "`#[target_feature(..)]` cannot be applied to safe trait method";
    assert!(stderr(&out).contains(reason), "{out:?}");
    fixture.assert_no_capture_artifacts();
}

#[test]
fn feature_stub_requires_every_incoming_edge_to_be_dead() {
    for scope in ["--select=selected", "--scope=crate"] {
        for (condition, dead) in [
            (r#"cfg!(target_feature = "avx2")"#, true),
            (r#"enabled || cfg!(target_feature = "avx2")"#, false),
            ("true", false),
        ] {
            let source = format!(
                r#"#![no_std]
#[target_feature(enable = "avx2")]
pub unsafe fn feature(x: u32) -> u32 {{ x }}
pub fn selected(x: u32, enabled: bool) -> u32 {{
    if {condition} {{ return unsafe {{ feature(x) }}; }}
    x
}}
"#,
            );
            let fixture = Capture::new(source.as_bytes());
            let out = fixture
                .command()
                .args([scope, "--panic=abort", "--assume-stub=feature"])
                .output()
                .unwrap();
            if dead {
                assert!(out.status.success(), "{} {}", stdout(&out), stderr(&out));
            } else {
                assert_refused(condition, &fixture, &out, "cannot erase a CPU feature requirement");
            }
        }
    }
}
