// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Trait bounds, where clauses, safe trait admission, and `--exclude-trait`
//! isolation.

use serde_json::Value;

use crate::{common::*, targets::captured_with_core};

// Closed where-clauses on definitions without generic parameters, such as
// `where Self: Sized` on a method of an impl for a concrete type. Capture
// admits them only when trait solving proves every bound outright.

const CLOSED_SELF_SIZED_IMPL: &[u8] = b"pub trait Tr { fn only() where Self: Sized; }\n\
    pub struct S;\n\
    impl Tr for S { fn only() where Self: Sized {} }\n\
    pub fn selected(x: u32) -> u32 { <S as Tr>::only(); x }\n";

#[test]
fn closed_where_clauses_on_non_generic_definitions_are_admitted() {
    let selected_cases: &[(&str, &[u8], &str)] = &[
        ("free fn", b"pub fn selected(x: u32) -> u32 where u32: Copy { x }\n", "selected"),
        // `'a` is late-bound, so it is not a generic parameter of `selected`.
        (
            "late-bound lifetime",
            b"pub fn selected<'a>(x: &'a u32) -> u32 where u32: Copy { *x }\n",
            "selected",
        ),
        ("call of impl method", CLOSED_SELF_SIZED_IMPL, "selected"),
        ("impl method root", CLOSED_SELF_SIZED_IMPL, "<S as Tr>::only"),
    ];
    for (name, source, root) in selected_cases {
        let fixture = Capture::new(source);
        let output = fixture.command().arg(format!("--select={root}")).output().unwrap();
        assert_eq!(output.status.code(), Some(0), "{name}: {output:?}");
        assert_eq!(status(&output)["status"], "captured", "{name}");
    }
    // The call reaches the impl method's body as a definition-keyed callee.
    let fixture = Capture::new(CLOSED_SELF_SIZED_IMPL);
    let output = fixture.selected_command().output().unwrap();
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    let bodies = fixture.lean_source().lines().filter(|line| line.starts_with("def body_")).count();
    assert_eq!(bodies, 2, "{}", fixture.lean_source());
    // Whole-crate capture requires every body, including the impl method.
    let fixture = Capture::new(CLOSED_SELF_SIZED_IMPL);
    let output = fixture.command().arg("--scope=crate").output().unwrap();
    assert_eq!(output.status.code(), Some(0), "whole crate: {output:?}");
}

#[test]
fn definition_outlives_bounds_keep_the_region_erased_body() {
    let src = br#"
        pub trait Value {
            type SelfType<'a> where Self: 'a;
            type AsBytes<'a>: AsRef<[u8]> + 'a where Self: 'a;
            fn fixed_width() -> Option<usize>;
            fn from_bytes<'a>(data: &'a [u8]) -> Self::SelfType<'a> where Self: 'a;
            fn as_bytes<'a, 'b: 'a>(value: &'a Self::SelfType<'b>) -> Self::AsBytes<'a> where Self: 'b;
        }
        impl Value for u64 {
            type SelfType<'a> = u64;
            type AsBytes<'a> = [u8; 8];
            fn fixed_width() -> Option<usize> { Some(8) }
            fn from_bytes<'a>(data: &'a [u8]) -> u64 where Self: 'a {
                u64::from_le_bytes(data.try_into().unwrap())
            }
            fn as_bytes<'a, 'b: 'a>(value: &'a u64) -> [u8; 8] where Self: 'b { value.to_le_bytes() }
        }
        impl Value for &[u8] {
            type SelfType<'a> = &'a [u8] where Self: 'a;
            type AsBytes<'a> = &'a [u8] where Self: 'a;
            fn fixed_width() -> Option<usize> { None }
            fn from_bytes<'a>(data: &'a [u8]) -> &'a [u8] where Self: 'a { data }
            fn as_bytes<'a, 'b: 'a>(value: &'a &'b [u8]) -> &'a [u8] where Self: 'b { value }
        }
        pub fn outlives<'a, 'b: 'a>(x: &'a u8, _y: &'b u8) -> &'a u8 { x }
        pub fn two<'a, 'b>(x: &'a u8, _y: &'b u8) -> &'a u8 { x }
        pub fn concrete(x: u32) -> u32 where u32: 'static { x }
        pub fn call(x: &u8) -> &u8 { outlives(x, x) }
    "#;
    for flags in [&[][..], &["--experimental-tree-borrows"][..]] {
        let fixture = Capture::new(src);
        let out = fixture
            .command()
            .args(flags)
            .args(["--scope=crate", "--panic=abort"])
            .output()
            .unwrap();
        assert!(out.status.success(), "{flags:?}: {}\n{}", stdout(&out), stderr(&out));
        let manifest = fixture.manifest();
        let bodies = manifest["program"]["bodies"].as_array().unwrap();
        let named = |suffix: &str| {
            let mut body = bodies
                .iter()
                .find(|b| b["identity"].as_str().unwrap().ends_with(suffix))
                .unwrap_or_else(|| panic!("missing {suffix}: {manifest}"))
                .clone();
            body.as_object_mut().unwrap().remove("identity");
            body
        };
        assert_eq!(named("outlives"), named("two"));
        for method in ["::from_bytes", "::as_bytes"] {
            let count =
                bodies.iter().filter(|b| b["identity"].as_str().unwrap().ends_with(method)).count();
            assert_eq!(count, 2, "{method}: {manifest}");
        }
    }
}

#[test]
fn definition_bounds_outside_checked_outlives_and_proven_traits_are_refused() {
    let trivial_bounds: &[&str] = &["--allow-unstable-feature=trivial_bounds"];
    let refused_cases: &[(&str, &[u8], &[&str], &str)] = &[
        (
            "unsatisfiable bound",
            b"#![feature(trivial_bounds)]\n\
              pub struct NotCopy;\n\
              pub fn selected(x: u32) -> u32 where NotCopy: Copy { x }\n",
            trivial_bounds,
            "closed bound trait or well-formedness predicates unsatisfied",
        ),
        (
            "outlives mixed with a trait bound",
            b"pub fn selected<'a, 'b: 'a>(x: &'a u32, _: &'b u32) -> u32 where u32: Copy { *x }\n",
            &[],
            "functions with generic or lifetime bounds are unsupported",
        ),
        (
            "outlives on a generic type",
            b"pub fn selected<'a, T: Copy + 'a>(x: &'a T) -> T { *x }\n",
            &[],
            "generic functions require quantified instantiation obligations",
        ),
        (
            "trait bound naming a region",
            b"pub fn selected(x: u32) -> u32 where &'static u32: Copy { x }\n",
            &[],
            "is not a closed positive trait predicate",
        ),
        (
            "trait bound with a nested late-bound region",
            b"pub fn selected(x: u32) -> u32 where fn(&u32): Copy { x }\n",
            &[],
            "is not a closed positive trait predicate",
        ),
        (
            "bound in an impl with an early-bound lifetime",
            b"pub struct S<'a>(pub &'a u32);\n\
              impl<'a> S<'a> { pub fn selected(x: u32) -> u32 where u32: Copy { x } }\n",
            &["--scope=crate"],
            "functions with generic or lifetime bounds are unsupported",
        ),
    ];
    for (name, source, args, expected) in refused_cases {
        let fixture = Capture::new(source);
        let mut command = fixture.command();
        if !args.iter().any(|arg| arg.starts_with("--scope=")) {
            command.arg("--select=selected");
        }
        let output = command.args(*args).output().unwrap();
        assert_refused(name, &fixture, &output, expected);
        let failure = status(&output);
        assert!(
            failure["status"] == "unsupported" && failure.to_string().contains(expected),
            "{name}: {failure}"
        );
    }
    // A closed bound whose solving overflows (the only way a closed goal is
    // ambiguous) never reaches capture: `rustc` rejects the crate even under
    // `trivial_bounds`. Capture's own refusal of ambiguous obligations is
    // defense in depth.
    let overflowing = Capture::new(
        b"#![feature(trivial_bounds)]\n\
          #![recursion_limit = \"16\"]\n\
          pub struct W<T>(T);\n\
          pub trait Tr {}\n\
          impl<T> Tr for T where W<T>: Tr {}\n\
          pub fn selected(x: u32) -> u32 where u8: Tr { x }\n",
    );
    let output = overflowing.selected_command().args(trivial_bounds).output().unwrap();
    assert_refused("overflowing bound", &overflowing, &output, "rustc rejected the compilation");
    assert_eq!(status(&output)["status"], "compiler_failed");
}

#[test]
fn whole_crate_admits_inline_hints_on_trait_method_declarations_only() {
    // rustc ignores (with a warning) `#[inline]` on a bodyless trait method;
    // capture admits the same modes `codegen_attrs` admits on bodies.
    let source = b"#![allow(unused_attributes)]\n\
        pub trait ConstantTimeEq {\n\
            #[inline]\n\
            fn ct_eq(&self, other: &Self) -> u8;\n\
            #[inline(always)]\n\
            fn ct_ne(&self, other: &Self) -> u8;\n\
            #[inline(never)]\n\
            fn ct_id(&self) -> u8;\n\
        }\n\
        pub fn zero() -> u64 { 0 }\n";
    let fixture = Capture::new(source);
    let output = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(
        output.status.success(),
        "inline hints on trait method declarations should pass whole-crate capture:\n{}\n{}",
        stdout(&output),
        stderr(&output)
    );

    // Other attributes on declarations, and `#[inline]` on non-method items,
    // stay refused.
    for (expected, source) in [
        (
            "AssocFn: unmodeled attribute",
            b"#![allow(unused_attributes)]\n\
              pub trait T { #[cold] fn f(&self) -> u8; }\n"
                .as_slice(),
        ),
        (
            "AssocConst",
            b"#![allow(unused_attributes)]\n\
              pub trait T { #[inline] const C: u8; }\n"
                .as_slice(),
        ),
    ] {
        let fixture = Capture::new(source);
        let output = fixture.command().arg("--scope=crate").output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{expected}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{expected}: {failure}");
        assert!(
            failure.to_string().contains(expected),
            "expected {expected:?} refusal, got {failure}"
        );
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn whole_crate_admits_safe_traits_impls_consts_and_refuses_unsafe_or_extern_obligations() {
    // Positive: safe traits (with bodyless Rust-ABI `AssocFn` and bodyless
    // `AssocConst`), inherent and trait `Impl`s, pure `Const` / `AssocConst`
    // items (`usize`, `[u8; N]`, fieldless enum), and array-length `AnonConst`s
    // all pass `--scope=crate` when every concrete body is scalar-admissible.
    let valid_crate = b"\
        pub const SIZE: usize = 4;\n\
        pub const BYTES: [u8; SIZE] = [1, 2, 3, 4];\n\
        pub enum Tag { Zero, One }\n\
        pub const DEFAULT_TAG: Tag = Tag::Zero;\n\
        pub trait Ops {\n\
            const BASE: usize;\n\
            fn step(x: usize) -> usize;\n\
        }\n\
        impl Tag {\n\
            pub fn as_u8(self) -> u8 {\n\
                match self { Tag::Zero => 0, Tag::One => 1 }\n\
            }\n\
        }\n\
        impl Ops for Tag {\n\
            const BASE: usize = 7;\n\
            fn step(x: usize) -> usize { x ^ 1 }\n\
        }\n";
    let ok_fixture = Capture::new(valid_crate);
    let ok_out = ok_fixture.command().arg("--scope=crate").output().unwrap();
    assert!(
        ok_out.status.success(),
        "expected safe trait/impl/const crate to capture:\n{}\n{}",
        stdout(&ok_out),
        stderr(&ok_out)
    );
    let manifest = ok_fixture.manifest();
    assert!(
        manifest["selected"]
            .as_array()
            .unwrap()
            .iter()
            .any(|b| b["path"].as_str().unwrap().contains("Tag::as_u8")),
        "{manifest}"
    );

    // Builtin `#[derive(Clone, Copy, PartialEq, Eq)]` emits `TrivialClone`,
    // `Copy`, `StructuralPartialEq`, `Clone`, `PartialEq`, and `Eq` impls: all
    // six impl items pass `whole_crate_item`, and Profile v2 captures the
    // derived `clone`, `assert_receiver_is_total_eq`, and `PartialEq::eq`
    // bodies (including projected discriminants through `&Derived`).
    let derived_crate = b"\
        #[derive(Clone, Copy, PartialEq, Eq)]\n\
        pub enum Derived { A, B }\n\
        pub fn ok(x: Derived) -> u8 { match x { Derived::A => 0, Derived::B => 1 } }\n";
    let drv_fixture = Capture::new(derived_crate);
    let drv_out = drv_fixture.command().arg("--scope=crate").output().unwrap();
    assert!(
        drv_out.status.success(),
        "expected derived fieldless enum crate to capture:\n{}\n{}",
        stdout(&drv_out),
        stderr(&drv_out)
    );
    let drv_manifest = drv_fixture.manifest();
    assert!(
        drv_manifest["selected"]
            .as_array()
            .unwrap()
            .iter()
            .any(|b| b["path"].as_str().unwrap().contains("as core::cmp::PartialEq>::eq")),
        "{drv_manifest}"
    );

    // A pure `Struct`-typed `Const` (`Hash([0; 32])`), its `AnonConst`
    // length, and the admitted `Struct` definition itself all capture.
    let struct_const_crate = b"\
        pub const HASH_SIZE: usize = 32;\n\
        pub struct Hash(pub [u8; HASH_SIZE]);\n\
        pub const EMPTY: Hash = Hash([0u8; HASH_SIZE]);\n\
        pub fn ok() -> u8 { 0 }\n";
    let sc_fixture = Capture::new(struct_const_crate);
    let sc_out = sc_fixture.command().arg("--scope=crate").output().unwrap();
    assert!(
        sc_out.status.success(),
        "expected struct const crate to capture:\n{}\n{}",
        stdout(&sc_out),
        stderr(&sc_out)
    );

    // A non-generic struct with a `Drop` impl captures cleanly under
    // `--scope=crate --panic=abort`.
    let drop_struct_crate = b"\
        pub struct G(pub u8);\n\
        impl Drop for G { fn drop(&mut self) {} }\n\
        pub fn ok() -> u8 { 0 }\n";
    let ds_fixture = Capture::new(drop_struct_crate);
    let ds_out = ds_fixture.command().args(["--scope=crate", "--panic=abort"]).output().unwrap();
    assert!(
        ds_out.status.success(),
        "expected Drop struct crate to capture under --panic=abort:\n{}\n{}",
        stdout(&ds_out),
        stderr(&ds_out)
    );

    // Recursive-ref and interior-mutable structs stay refused.
    for (name, source, path) in [
        (
            "recursive_struct",
            "pub struct L { pub next: Option<&'static L> }\npub fn ok() -> u8 { 0 }\n",
            "L",
        ),
        (
            "unsafecell_struct",
            "pub struct C(pub core::cell::UnsafeCell<u8>);\npub fn ok() -> u8 { 0 }\n",
            "C",
        ),
    ] {
        let fixture = Capture::new(source.as_bytes());
        let output = fixture.command().arg("--scope=crate").output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(
            failure["unsupported"].as_array().unwrap().iter().any(|item| item["path"] == path),
            "{name}: expected {path} refusal, got {failure}"
        );
        fixture.assert_no_capture_artifacts();
    }

    // Negative cases: each unmodeled or unsafe non-callable obligation must
    // fail closed under `--scope=crate`.
    let refused_cases: &[(&str, &[u8], &str)] = &[
        (
            "unsafe_trait",
            b"pub unsafe trait Bad { fn f(); }\npub fn ok() -> u8 { 0 }\n",
            "whole-crate obligation is unsupported: Trait (unsafe trait)",
        ),
        (
            "unsafe_trait_method",
            b"pub trait UnsafeMethod { unsafe fn f(x: u8); }\npub fn ok() -> u8 { 0 }\n",
            "unsafe trait method declarations are unsupported",
        ),
        (
            "unsafe_trait_method_with_impl",
            b"pub trait UnsafeMethod { unsafe fn f(x: u8); }\n\
              pub enum E { A }\n\
              impl UnsafeMethod for E { unsafe fn f(x: u8) {} }\n\
              pub fn ok() -> u8 { 0 }\n",
            "unsafe trait method declarations are unsupported",
        ),
        (
            "auto_trait",
            b"#![feature(auto_traits)]\n\
              pub auto trait MyAuto {}\n\
              pub fn ok() -> u8 { 0 }\n",
            "#![feature(auto_traits)] is unsupported during capture",
        ),
        (
            "unsafe_impl",
            b"pub enum E { A }\n\
              pub unsafe trait Marker {}\n\
              unsafe impl Marker for E {}\n\
              pub fn ok() -> u8 { 0 }\n",
            "whole-crate obligation is unsupported: Impl { of_trait: true } (unsafe impl)",
        ),
        (
            "manual_trivial_clone_impl",
            b"#![feature(trivial_clone)]\n\
              #[derive(Clone, Copy)]\n\
              pub enum E { A }\n\
              pub enum M { X }\n\
              impl Clone for M { fn clone(&self) -> Self { M::X } }\n\
              #[automatically_derived]\n\
              unsafe impl core::clone::TrivialClone for M {}\n\
              pub fn ok() -> u8 { 0 }\n",
            "#![feature(trivial_clone)] is unsupported during capture",
        ),
        (
            "negative_impl",
            b"#![feature(negative_impls)]\n\
              pub enum E { A }\n\
              pub trait Tr {}\n\
              impl !Tr for E {}\n\
              pub fn ok() -> u8 { 0 }\n",
            "#![feature(negative_impls)] is unsupported during capture",
        ),
        (
            "extern_bodyless_fn",
            b"unsafe extern \"C\" { pub fn ext(); }\npub fn ok() -> u8 { 0 }\n",
            "whole-crate obligation is unsupported: Fn",
        ),
        (
            "trait_extern_c_assoc_fn",
            b"pub trait ForeignAbi { extern \"C\" fn f(); }\npub fn ok() -> u8 { 0 }\n",
            "only non-variadic Rust ABI functions are admitted",
        ),
        (
            "trait_linkage_assoc_fn",
            b"#![feature(linkage)]\n\
              pub trait WeakMethod { #[linkage = \"weak\"] fn f(); }\n\
              pub fn ok() -> u8 { 0 }\n",
            "#![feature(linkage)] is unsupported during capture",
        ),
        (
            "unsafe_const",
            b"pub const BAD: usize = unsafe { 1 };\npub fn ok() -> u8 { 0 }\n",
            "unsafe blocks are unsupported in constants",
        ),
        (
            "pointer_const",
            b"pub const PTR: *const u8 = core::ptr::null();\npub fn ok() -> u8 { 0 }\n",
            "unsupported constant type",
        ),
        (
            "ref_const",
            b"pub const MSG: &str = \"hello\";\npub fn ok() -> u8 { 0 }\n",
            "unsupported constant type",
        ),
        (
            "float_const",
            b"pub const F: f64 = 1.0;\npub fn ok() -> u8 { 0 }\n",
            "unsupported constant type",
        ),
        (
            "unsafe_generic_assoc_const",
            b"pub trait Tr { const C: usize; }\n\
              impl<T> Tr for T { const C: usize = unsafe { 1 }; }\n\
              pub fn ok() -> u8 { 0 }\n",
            "unsafe blocks are unsupported in constants",
        ),
        (
            "inline_const",
            b"pub fn ok() -> u8 { let () = const { }; 0 }\n",
            "whole-crate obligation is unsupported: InlineConst",
        ),
    ];
    for (name, source, expected) in refused_cases {
        let fixture = Capture::new(source);
        let output = fixture.command().arg("--scope=crate").output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(
            failure.to_string().contains(expected),
            "{name}: expected {expected:?}, got {failure}"
        );
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn exclude_trait_captures_unreferenced_impls_and_nested_defs_in_crate_scope() {
    let source = b"\
        #[derive(Debug)]\n\
        pub enum Code { Ok, Err }\n\
        impl core::fmt::Display for Code {\n\
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                const PAD: usize = 1;\n\
                let tag = || const { PAD + 1 };\n\
                let _ = tag();\n\
                match self {\n\
                    Code::Ok => f.write_str(\"ok\"),\n\
                    Code::Err => f.write_str(\"err\"),\n\
                }\n\
            }\n\
        }\n\
        impl core::error::Error for Code {}\n\
        pub fn zero() -> u64 { 0 }\n";
    let fixture = Capture::new(source);
    let output = fixture
        .command()
        .args([
            "--scope=crate",
            "--exclude-trait=core::fmt::Display",
            "--exclude-trait=core::fmt::Debug",
            "--exclude-trait=core::error::Error",
        ])
        .output()
        .expect("capture crate with excluded traits");
    assert!(
        output.status.success(),
        "expected capture success:\n{}\n{}",
        stdout(&output),
        stderr(&output)
    );
    let manifest = fixture.manifest();
    assert_eq!(
        manifest["program"]["scope"],
        serde_json::json!({
            "kind": "crate",
            "excluded_traits": [
                "core::error::Error",
                "core::fmt::Debug",
                "core::fmt::Display",
            ]
        })
    );
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    assert_eq!(bodies.len(), 1, "{manifest}");
    assert_eq!(manifest["selected"][0]["path"], "zero");

    let census = manifest["census"].as_array().unwrap();
    let excluded: Vec<&Value> =
        census.iter().filter(|item| item.get("excluded_by").is_some()).collect();
    assert!(
        excluded.len() >= 6,
        "expected derived Debug, Display + fmt + nested const/closure/inline-const, and Error impls in census: {excluded:?}"
    );
    for item in &excluded {
        assert_eq!(item["selected"], false, "excluded item must not be selected: {item}");
    }
    assert!(
        excluded.iter().any(|i| i["excluded_by"] == "core::fmt::Debug"),
        "missing Debug exclusion: {excluded:?}"
    );
    assert!(
        excluded.iter().any(|i| i["excluded_by"] == "core::fmt::Display"
            && i["path"].as_str().unwrap().contains("fmt")),
        "missing Display::fmt exclusion: {excluded:?}"
    );
    assert!(
        excluded.iter().any(|i| i["excluded_by"] == "core::fmt::Display" && i["kind"] == "Closure"),
        "missing nested closure exclusion: {excluded:?}"
    );
    assert!(
        excluded.iter().any(|i| i["excluded_by"] == "core::fmt::Display"
            && (i["kind"] == "InlineConst"
                || i["kind"].as_str().is_some_and(|k| k.starts_with("Const")))),
        "missing nested const exclusion: {excluded:?}"
    );
    assert!(
        excluded.iter().any(|i| i["excluded_by"] == "core::error::Error"),
        "missing Error exclusion: {excluded:?}"
    );

    // Without `--exclude-trait`, crate scope omits `excluded_traits` and
    // `excluded_by`.
    let plain = Capture::new(b"pub fn zero() -> u64 { 0 }\n");
    let plain_out = plain.command().arg("--scope=crate").output().unwrap();
    assert!(plain_out.status.success(), "{plain_out:?}");
    let plain_manifest = plain.manifest();
    assert_eq!(plain_manifest["program"]["scope"], serde_json::json!({"kind": "crate"}));
    for item in plain_manifest["census"].as_array().unwrap() {
        assert!(item.get("excluded_by").is_none(), "unexpected excluded_by: {item}");
    }
}

#[test]
fn exclude_trait_refuses_direct_transitive_and_default_method_references() {
    // Direct call to `<E as Display>::fmt`.
    let direct = Capture::new(
        b"pub enum E { A }\n\
          impl core::fmt::Display for E {\n\
              fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                  f.write_str(\"a\")\n\
              }\n\
          }\n\
          pub fn calls_display(e: &E, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
              <E as core::fmt::Display>::fmt(e, f)\n\
          }\n",
    );
    let out = direct
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Display"])
        .output()
        .unwrap();
    assert_refused("direct Display::fmt call", &direct, &out, "excluded");
    assert!(status(&out).to_string().contains("core::fmt::Display"), "{out:?}");

    // Transitive call through an unexported helper.
    let transitive = Capture::new(
        b"pub enum E { A }\n\
          impl core::fmt::Display for E {\n\
              fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                  f.write_str(\"a\")\n\
              }\n\
          }\n\
          fn helper(e: &E, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
              <E as core::fmt::Display>::fmt(e, f)\n\
          }\n\
          pub fn entry(e: &E, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
              helper(e, f)\n\
          }\n",
    );
    let out = transitive
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Display"])
        .output()
        .unwrap();
    assert_refused("transitive Display::fmt call", &transitive, &out, "excluded");

    // Inherited default method `<E as core::error::Error>::source` on an empty
    // impl.
    let inherited = Capture::new(
        b"#[derive(Debug)]\n\
          pub enum E { A }\n\
          impl core::fmt::Display for E {\n\
              fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                  f.write_str(\"a\")\n\
              }\n\
          }\n\
          impl core::error::Error for E {}\n\
          pub fn check_source(e: &E) -> bool {\n\
              <E as core::error::Error>::source(e).is_none()\n\
          }\n",
    );
    let out = inherited
        .command()
        .args([
            "--scope=crate",
            "--exclude-trait=core::fmt::Debug",
            "--exclude-trait=core::fmt::Display",
            "--exclude-trait=core::error::Error",
        ])
        .output()
        .unwrap();
    assert_refused("inherited Error::source call", &inherited, &out, "excluded");
    assert!(status(&out).to_string().contains("core::error::Error"), "{out:?}");
}

#[test]
fn exclude_trait_refuses_fn_ptr_const_and_dyn_unsize_references() {
    // Fn-ptr reification of `<E as Debug>::fmt`.
    let fn_ptr = Capture::new(
        b"#[derive(Debug)]\n\
          pub enum E { A }\n\
          pub fn take_ptr() -> fn(&E, &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
              <E as core::fmt::Debug>::fmt\n\
          }\n",
    );
    let out = fn_ptr
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Debug"])
        .output()
        .unwrap();
    assert_refused("fn-ptr reification", &fn_ptr, &out, "excluded");

    // Fn-item reference inside a verified const item (CTFE MIR).
    let const_ref = Capture::new(
        b"#[derive(Debug)]\n\
          pub enum E { A }\n\
          pub const C: u64 = { let _ = <E as core::fmt::Debug>::fmt; 42 };\n\
          pub fn zero() -> u64 { C }\n",
    );
    let out = const_ref
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Debug"])
        .output()
        .unwrap();
    assert_refused("const fn-item reference", &const_ref, &out, "excluded");

    // Unsize coercion to `&dyn core::fmt::Debug`.
    let dyn_ref = Capture::new(
        b"#[derive(Debug)]\n\
          pub enum E { A }\n\
          pub fn as_dyn(e: &E) -> &dyn core::fmt::Debug {\n\
              e\n\
          }\n",
    );
    let out = dyn_ref
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Debug"])
        .output()
        .unwrap();
    assert_refused("dyn Debug unsize coercion", &dyn_ref, &out, "excluded");

    // Unsize coercion to a subtrait `&dyn SubDebug` whose supertrait is
    // `Debug`.
    let supertrait_dyn = Capture::new(
        b"#[derive(Debug)]\n\
          pub enum E { A }\n\
          pub trait SubDebug: core::fmt::Debug {}\n\
          impl SubDebug for E {}\n\
          pub fn as_sub(e: &E) -> &dyn SubDebug {\n\
              e\n\
          }\n",
    );
    let out = supertrait_dyn
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Debug"])
        .output()
        .unwrap();
    assert_refused("dyn SubDebug supertrait unsize", &supertrait_dyn, &out, "excluded");
}

#[test]
fn exclude_trait_refuses_non_allowlisted_select_spoof_and_unsafe_nested_items() {
    // Non-allowlisted traits are refused.
    for bad_trait in ["core::clone::Clone", "core::ops::Drop"] {
        let fixture = Capture::new(b"pub fn zero() -> u64 { 0 }\n");
        let out = fixture
            .command()
            .args(["--scope=crate", "--exclude-trait", bad_trait])
            .output()
            .unwrap();
        assert_refused(bad_trait, &fixture, &out, "not in the closed --exclude-trait allowlist");
    }

    // `--select` and `--instantiate` with `--exclude-trait` are refused.
    let sel_fixture = Capture::new(b"pub fn selected() -> u64 { 0 }\n");
    let out =
        sel_fixture.selected_command().arg("--exclude-trait=core::fmt::Debug").output().unwrap();
    assert_refused("--select + --exclude-trait", &sel_fixture, &out, "--scope crate");

    let inst_fixture = Capture::new(b"pub fn poly<T>(x: T) -> T { x }\n");
    let out = inst_fixture
        .command()
        .args([
            "--instantiate={\"path\":\"poly\",\"args\":[\"u64\"]}",
            "--exclude-trait=core::fmt::Debug",
        ])
        .output()
        .unwrap();
    assert_refused("--instantiate + --exclude-trait", &inst_fixture, &out, "--scope crate");

    // Local look-alike `core::fmt::Debug` trait is NOT matched by diagnostic
    // item.
    let spoof = Capture::new(
        b"pub mod core {\n\
              pub mod fmt {\n\
                  pub trait Debug { fn bad(&self) -> &'static dyn Send; }\n\
              }\n\
          }\n\
          pub enum S { A }\n\
          impl crate::core::fmt::Debug for S {\n\
              fn bad(&self) -> &'static dyn Send { &() }\n\
          }\n\
          pub fn zero() -> u64 { 0 }\n",
    );
    let out = spoof
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Debug"])
        .output()
        .unwrap();
    assert_refused(
        "local Debug trait spoof",
        &spoof,
        &out,
        "marker-only trait objects without a principal trait are unsupported",
    );

    // Crate-wide escape hatches nested inside an excluded impl stay refused.
    let smuggled_export = Capture::new(
        b"pub enum S { A }\n\
          impl core::fmt::Display for S {\n\
              fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                  #[unsafe(no_mangle)]\n\
                  pub fn smuggled() -> u64 { 0 }\n\
                  f.write_str(\"s\")\n\
              }\n\
          }\n\
          pub fn zero() -> u64 { 0 }\n",
    );
    let out = smuggled_export
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Display"])
        .output()
        .unwrap();
    assert_refused("smuggled no_mangle inside excluded impl", &smuggled_export, &out, "smuggled");
    assert!(status(&out).to_string().contains("NO_MANGLE"), "{out:?}");

    // Nested `static` (including `#[used] static`) inside an excluded impl
    // stays required and fails closed.
    let nested_static = Capture::new(
        b"pub enum S { A }\n\
          impl core::fmt::Display for S {\n\
              fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                  #[used]\n\
                  static KEEP: u64 = 1;\n\
                  let _ = KEEP;\n\
                  f.write_str(\"s\")\n\
              }\n\
          }\n\
          pub fn zero() -> u64 { 0 }\n",
    );
    let out = nested_static
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Display"])
        .output()
        .unwrap();
    assert_refused("nested #[used] static inside excluded impl", &nested_static, &out, "KEEP");
    assert!(status(&out).to_string().contains("Static"), "{out:?}");

    // Negative trait impl of an excluded trait stays refused by
    // `admit_safe_impl`. `negative_impls` must be explicitly allowed so the
    // capture gets past the feature allowlist and reaches that refusal.
    let neg_impl = Capture::new(
        b"#![feature(negative_impls)]\n\
          pub enum S { A }\n\
          impl !core::fmt::Display for S {}\n\
          pub fn zero() -> u64 { 0 }\n",
    );
    let out = neg_impl
        .command()
        .args([
            "--scope=crate",
            "--exclude-trait=core::fmt::Display",
            "--allow-unstable-feature=negative_impls",
        ])
        .output()
        .unwrap();
    assert_refused("negative excluded trait impl", &neg_impl, &out, "negative polarity");
    // Without the opt-in, the feature allowlist refuses the crate first.
    let out = neg_impl
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Display"])
        .output()
        .unwrap();
    assert_refused(
        "negative excluded trait impl without opt-in",
        &neg_impl,
        &out,
        "#![feature(negative_impls)] is unsupported",
    );
}

#[test]
fn exclude_trait_keeps_unsafe_and_asm_items_required() {
    // Excluded code is never extracted, so an excluded impl must not be able
    // to act without a call edge. Inline assembly can register a pre-`main`
    // constructor in `.init_array`; such an item stays required and fails
    // closed instead of being silently excluded.
    let init_array_asm = Capture::new(
        b"pub enum S { A }\n\
          impl core::fmt::Display for S {\n\
              fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                  unsafe {\n\
                      core::arch::asm!(\n\
                          \".pushsection .init_array,\\\"aw\\\"\",\n\
                          \".quad 2f\",\n\
                          \".popsection\",\n\
                          \"2:\",\n\
                      );\n\
                  }\n\
                  f.write_str(\"s\")\n\
              }\n\
          }\n\
          pub fn zero() -> u64 { 0 }\n",
    );
    let out = init_array_asm
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Display"])
        .output()
        .unwrap();
    assert_refused(
        "init_array asm inside excluded impl",
        &init_array_asm,
        &out,
        "<S as core::fmt::Display>::fmt",
    );

    // A user-written `unsafe` block keeps the method required (here it then
    // fails closed on the unsupported `Formatter::debug_struct` call rather
    // than being excluded).
    let unsafe_block = Capture::new(
        b"pub enum S { A }\n\
          impl core::fmt::Debug for S {\n\
              fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                  let _ = unsafe { core::mem::transmute::<u8, i8>(1) };\n\
                  f.debug_struct(\"S\").finish()\n\
              }\n\
          }\n\
          pub fn zero() -> u64 { 0 }\n",
    );
    let out = unsafe_block
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Debug"])
        .output()
        .unwrap();
    assert_refused(
        "unsafe block inside excluded impl",
        &unsafe_block,
        &out,
        "<S as core::fmt::Debug>::fmt",
    );

    // A nested naked function needs no `unsafe` block around `naked_asm!`, so
    // the inline-assembly check alone keeps it required.
    let naked_asm = Capture::new(
        b"pub enum S { A }\n\
          impl core::fmt::Display for S {\n\
              fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                  #[unsafe(naked)]\n\
                  extern \"C\" fn tramp() { core::arch::naked_asm!(\"ret\") }\n\
                  f.write_str(\"s\")\n\
              }\n\
          }\n\
          pub fn zero() -> u64 { 0 }\n",
    );
    let out = naked_asm
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Display"])
        .output()
        .unwrap();
    assert_refused("naked_asm fn inside excluded impl", &naked_asm, &out, "tramp");

    // A nested `unsafe fn` may perform unsafe operations without an `unsafe`
    // block, so its signature alone keeps it required (here it then fails
    // for its own reason, a trait-object return).
    let unsafe_fn = Capture::new(
        b"pub enum S { A }\n\
          impl core::fmt::Display for S {\n\
              fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                  #[allow(dead_code)]\n\
                  unsafe fn poke() -> &'static dyn Send { panic!() }\n\
                  f.write_str(\"s\")\n\
              }\n\
          }\n\
          pub fn zero() -> u64 { 0 }\n",
    );
    let out = unsafe_fn
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Display"])
        .output()
        .unwrap();
    assert_refused("unsafe fn inside excluded impl", &unsafe_fn, &out, "poke");

    // `format_args!` lowering emits compiler-generated `unsafe` blocks; they
    // do not block exclusion.
    let format_args = Capture::new(
        b"pub struct P(pub u8);\n\
          impl core::fmt::Display for P {\n\
              fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                  write!(f, \"{:>4}\", self.0)\n\
              }\n\
          }\n\
          pub fn zero() -> u64 { 0 }\n",
    );
    let out = format_args
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Display"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0), "format_args inside excluded impl: {out:?}");
}

#[test]
fn exclude_trait_refuses_descendants_of_nested_impls_for_their_own_reason() {
    // Nested trait impl inside `<S as Display>::fmt`: its method must remain
    // required and fail for its own reason (not silently excluded).
    let nested_trait_impl = Capture::new(
        b"pub enum S { A }\n\
          pub trait Api { fn m(&self) -> u64; }\n\
          impl core::fmt::Display for S {\n\
              fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                  impl Api for u64 {\n\
                      fn m(&self) -> u64 {\n\
                          unsafe { *(*self as usize as *const u64) }\n\
                      }\n\
                  }\n\
                  f.write_str(\"s\")\n\
              }\n\
          }\n\
          pub fn zero() -> u64 { 0 }\n",
    );
    let out = nested_trait_impl
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Display"])
        .output()
        .unwrap();
    assert_refused(
        "nested trait impl inside Display",
        &nested_trait_impl,
        &out,
        "mixes reference and raw-pointer locals",
    );
    assert!(!status(&out).to_string().contains("excluded"), "{out:?}");

    // Nested inherent impl inside `<S as Debug>::fmt`: its method must remain
    // required and fail for its own reason.
    let nested_inherent = Capture::new(
        b"pub enum S { A }\n\
          pub enum T { B }\n\
          impl core::fmt::Debug for S {\n\
              fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                  impl T {\n\
                      pub fn evil(&self) -> u64 {\n\
                          unsafe { *(8usize as *const u64) }\n\
                      }\n\
                  }\n\
                  f.write_str(\"s\")\n\
              }\n\
          }\n\
          pub fn zero() -> u64 { 0 }\n",
    );
    let out = nested_inherent
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Debug"])
        .output()
        .unwrap();
    assert_refused(
        "nested inherent impl inside Debug",
        &nested_inherent,
        &out,
        "mixes reference and raw-pointer locals",
    );
    assert!(!status(&out).to_string().contains("excluded"), "{out:?}");

    // Nested `Drop` impl inside `<S as Debug>::fmt`: its `drop` method must
    // remain required and fail for its own reason.
    let nested_drop = Capture::new(
        b"pub enum S { A }\n\
          pub enum K { C }\n\
          impl core::fmt::Debug for S {\n\
              fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                  impl Drop for K {\n\
                      fn drop(&mut self) {\n\
                          unsafe { *(8usize as *mut u64) = 0; }\n\
                      }\n\
                  }\n\
                  f.write_str(\"s\")\n\
              }\n\
          }\n\
          pub fn zero() -> u64 { 0 }\n",
    );
    let out = nested_drop
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Debug"])
        .output()
        .unwrap();
    assert_refused(
        "nested Drop impl inside Debug",
        &nested_drop,
        &out,
        "mixes reference and raw-pointer locals",
    );
    assert!(!status(&out).to_string().contains("excluded"), "{out:?}");
}

#[test]
fn exclude_trait_refuses_nonlocal_callee_predicates_and_promoted_mir() {
    // Non-local `FnDef` (`DebugSet::entries`) whose elaborated predicates
    // require `E: core::fmt::Debug` fails closed with the trait-bound
    // diagnostic.
    let nonlocal_pred = Capture::new(
        b"#[derive(Debug)]\n\
          pub enum E { A }\n\
          pub const C: u64 = { let _ = core::fmt::DebugSet::entries::<E, Option<E>>; 42 };\n\
          pub fn zero() -> u64 { C }\n",
    );
    let out = nonlocal_pred
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Debug"])
        .output()
        .unwrap();
    assert_refused("non-local DebugSet::entries Debug bound", &nonlocal_pred, &out, "trait bound");
    assert!(status(&out).to_string().contains("core::fmt::Debug"), "{out:?}");

    // Non-local trait method (`ToString::to_string`) whose own predicates
    // only require `E: ToString`, but which resolves through the blanket
    // `impl<T: Display + ?Sized> ToString for T`, fails closed on the
    // resolved impl's `Display` bound.
    let nonlocal_blanket = Capture::new(
        b"pub enum E { A }\n\
          impl core::fmt::Display for E {\n\
              fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                  f.write_str(\"e\")\n\
              }\n\
          }\n\
          pub const C: u64 = { let _ = <E as std::string::ToString>::to_string; 42 };\n\
          pub fn zero() -> u64 { C }\n",
    );
    let out = nonlocal_blanket
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Display"])
        .output()
        .unwrap();
    assert_refused(
        "non-local ToString blanket impl Display bound",
        &nonlocal_blanket,
        &out,
        "trait bound",
    );
    assert!(status(&out).to_string().contains("core::fmt::Display"), "{out:?}");

    // Non-local trait method (`ToString::to_string`) whose own predicates
    // only require `E: ToString`, but which resolves through the blanket
    // `impl<T: Display + ?Sized> ToString for T`, fails closed on the
    // resolved impl's `Display` bound.
    let nonlocal_blanket = Capture::new(
        b"pub enum E { A }\n\
          impl core::fmt::Display for E {\n\
              fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                  f.write_str(\"e\")\n\
              }\n\
          }\n\
          pub const C: u64 = { let _ = <E as std::string::ToString>::to_string; 42 };\n\
          pub fn zero() -> u64 { C }\n",
    );
    let out = nonlocal_blanket
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Display"])
        .output()
        .unwrap();
    assert_refused(
        "non-local ToString blanket impl Display bound",
        &nonlocal_blanket,
        &out,
        "trait bound",
    );
    assert!(status(&out).to_string().contains("core::fmt::Display"), "{out:?}");

    // Promoted constant body referencing an excluded impl item fails closed
    // via `tcx.promoted_mir`.
    let promoted_const = Capture::new(
        b"#[derive(Debug)]\n\
          pub enum E { A }\n\
          pub const C: u64 = {\n\
              let _r: &'static fn(&E, &mut core::fmt::Formatter<'_>) -> core::fmt::Result =\n\
                  &(<E as core::fmt::Debug>::fmt\n\
                      as fn(&E, &mut core::fmt::Formatter<'_>) -> core::fmt::Result);\n\
              42\n\
          };\n\
          pub fn zero() -> u64 { C }\n",
    );
    let out = promoted_const
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Debug"])
        .output()
        .unwrap();
    assert_refused("promoted MIR excluded item", &promoted_const, &out, "promoted");
    assert!(status(&out).to_string().contains("excluded"), "{out:?}");
}

const EXCLUDE_ALL: [&str; 4] = [
    "--scope=crate",
    "--exclude-trait=core::fmt::Debug",
    "--exclude-trait=core::fmt::Display",
    "--exclude-trait=core::error::Error",
];

/// Panics that format only integers, booleans, and `core` errors built from
/// them cannot run a local impl, so excluding the traits removes the impls and
/// nothing else. This holds for each mode, also for those in which the claim
/// leaves out some runs
/// (`exclude_trait_refuses_erased_panics_that_the_claim_does_not_rule_out`).
#[test]
fn exclude_trait_keeps_panics_that_format_sysroot_types() {
    let source = "#[derive(Debug)]\n\
        pub struct Hidden(pub u8);\n\
        pub fn eq(a: &[u8], b: &[u8]) -> usize { assert_eq!(a.len(), b.len()); a.len() }\n\
        pub fn ne(a: u32, b: u32) -> u32 { assert_ne!(a, b, \"got {} and {:?}\", a, b); a }\n\
        pub fn debug_eq(a: bool, b: bool) -> bool { debug_assert_eq!(a, b); a }\n\
        pub fn message(a: u64) -> u64 { if a == 0 { panic!(\"{a}\") } a }\n\
        pub fn unwrap(r: Result<u32, core::num::TryFromIntError>) -> u32 { r.unwrap() }\n";
    let program = |source: &str, args: &[&str]| {
        let fixture = Capture::new(source.as_bytes());
        let out = fixture.command().args(args).output().unwrap();
        assert!(out.status.success(), "{args:?}: {}", stdout(&out));
        fixture.manifest()["program"]["bodies"].as_array().unwrap().clone()
    };
    let terminators = |bodies: &[serde_json::Value]| -> Vec<_> {
        let blocks = bodies.iter().flat_map(|b| b["blocks"].as_array().unwrap());
        blocks.map(|b| b["terminator"].clone()).collect()
    };
    for mode in [&[][..], &["--experimental-tree-borrows"], &["--concurrent"]] {
        for panic in ["--panic=abort", "--panic=unwind"] {
            let excluded = program(source, &[&EXCLUDE_ALL[..], mode, &[panic]].concat());
            assert_eq!(excluded.len(), 5, "{excluded:?}");
            // The derived impl does not capture. Compare with a crate without
            // it.
            let plain = source.replace("#[derive(Debug)]", "");
            let plain = program(&plain, &[&["--scope=crate"][..], mode, &[panic]].concat());
            assert_eq!(terminators(&excluded), terminators(&plain), "{mode:?} {panic}");
        }
    }
}

/// A bound on an excluded trait is accepted only for a closed set of types.
/// Their impls use no local impl, which for a raw pointer holds whatever its
/// pointee is.
#[test]
fn exclude_trait_bounds_accept_only_types_without_local_impls() {
    let capture = |types: &[&str]| {
        // `Result::<T, E>::unwrap` needs `E: Debug`.
        let uses: String =
            types.iter().map(|ty| format!("let _ = Result::<u8, {ty}>::unwrap;\n")).collect();
        let fixture = Capture::new(
            format!(
                "extern crate alloc;\n\
                 #[derive(Debug)]\n\
                 pub struct Local(pub u8);\n\
                 pub const C: u64 = {{ {uses} let _ = <u8 as ToString>::to_string; 42 }};\n\
                 pub fn zero() -> u64 {{ C }}\n"
            )
            .as_bytes(),
        );
        let out = fixture.command().args(EXCLUDE_ALL).output().unwrap();
        (fixture, out)
    };
    let (_, out) = capture(&[
        "(u8, char, f64, bool, ())",
        "&'static mut [[i128; 3]]",
        "&'static str",
        "*const u8",
        "(*const Local, &'static *mut Local)",
        "Option<core::cmp::Ordering>",
        "core::num::NonZeroU32",
        "core::ops::RangeInclusive<usize>",
        "core::cell::RefCell<u8>",
        "core::num::ParseIntError",
        "core::str::Utf8Error",
        "alloc::string::String",
        "alloc::boxed::Box<[alloc::vec::Vec<*const u8>]>",
        "alloc::string::FromUtf8Error",
    ]);
    assert!(out.status.success(), "{}", stdout(&out));
    let refused = [
        "Local",
        "&'static Local",
        "[Local; 0]",
        "(u8, Local)",
        "Option<Local>",
        "core::marker::PhantomData<Local>",
        "alloc::vec::Vec<Local>",
        "alloc::boxed::Box<[Local]>",
        // These can hide the type of a value that they refer to.
        "&'static dyn core::any::Any",
        "alloc::boxed::Box<dyn core::any::Any + Send>",
        "core::fmt::Arguments<'static>",
        "std::io::Error",
        // These hold a raw pointer, which their impls could read through.
        "core::ptr::NonNull<u8>",
        "Option<*const u8>",
        "alloc::rc::Rc<u8>",
        // The closed set leaves function pointers out.
        "fn()",
    ];
    for ty in refused {
        let (fixture, out) = capture(&[ty]);
        assert_refused(ty, &fixture, &out, "trait bound) may run an excluded impl");
    }
}

/// A panic that formats a local type would run its excluded impl. Capture
/// erases the tail of such a panic to a block that faults, so a verified body
/// never gets there, and the exclusion does not refuse the function.
#[test]
fn exclude_trait_keeps_functions_whose_erased_panics_format_local_types() {
    let source = "#[derive(Debug, PartialEq, Clone, Copy)]\n\
        pub enum E { A }\n\
        pub fn eq(a: E, b: E) { assert_eq!(a, b); }\n\
        pub fn ne(a: Option<E>, b: Option<E>) { assert_ne!(a, b); }\n\
        pub fn by_ref(a: &E, b: &E) { assert_eq!(a, b, \"{a:?} is not {b:?}\"); }\n\
        pub fn message(a: u8, b: u8, e: E) { assert_eq!(a, b, \"{e:?}\"); }\n\
        pub fn panic(e: E) { panic!(\"{:?}\", e) }\n\
        pub fn with_owned(e: E) { let _owned = Box::new(1u8); assert_eq!(e, E::A); }\n\
        fn any<T: core::fmt::Debug + PartialEq>(a: T, b: T) { assert_eq!(a, b); }\n\
        pub fn generic(a: E, b: E) { any(a, b) }\n\
        pub fn closure(a: E, b: E) { let c = |a: E, b: E| assert_eq!(a, b); c(a, b) }\n";
    let blocks = |target: &str, text: &str, panic: &str| {
        // The helper asks for crate scope itself.
        let args = [&EXCLUDE_ALL[1..], &[panic]].concat();
        let manifest = captured_with_core(target, text, &args).manifest();
        let bodies = manifest["program"]["bodies"].as_array().unwrap();
        bodies.iter().map(|b| b["blocks"].clone()).collect::<Vec<_>>()
    };
    // The derived impl does not capture. Compare with an empty one, which
    // changes nothing in the functions that would run it.
    let empty_impl = format!(
        "{}impl core::fmt::Debug for E {{\n\
             fn fmt(&self, _: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {{ Ok(()) }}\n\
         }}\n",
        source.replace("Debug, ", "")
    );
    for (target, panic) in [
        ("x86_64-unknown-linux-gnu", "--panic=abort"),
        ("x86_64-unknown-linux-gnu", "--panic=unwind"),
        ("armv7-unknown-linux-gnueabihf", "--panic=unwind"),
    ] {
        let excluded = blocks(target, source, panic);
        assert!(!excluded.is_empty());
        assert_eq!(excluded, blocks(target, &empty_impl, panic));
        let faulting = excluded
            .iter()
            .flat_map(|blocks| blocks.as_array().unwrap())
            .filter(|b| {
                b["terminator"]["kind"] == "unsupported"
                    && b["statements"].as_array().unwrap().is_empty()
            })
            .count();
        assert!(faulting >= 8, "{target} {panic}: {excluded:?}");
    }
}

/// Every other use of the excluded impl for a local type is refused, even in a
/// body that also has an erased panic with the same use.
#[test]
fn exclude_trait_refuses_live_uses_of_impls_for_local_types() {
    let local_impl = "use core::fmt::{Debug, Formatter, Result as FmtResult};\n\
        #[derive(PartialEq, Clone, Copy)]\n\
        pub enum E { A }\n\
        impl Debug for E { fn fmt(&self, _: &mut Formatter<'_>) -> FmtResult { Ok(()) } }\n";
    let capture = |body: &str, args: &[&str]| {
        let fixture = Capture::new(format!("{local_impl}{body}\n").as_bytes());
        let out = fixture.command().args(args).output().unwrap();
        (fixture, out)
    };
    let item = "references excluded item `<E as std::fmt::Debug>::fmt`";
    let bound = "trait bound) may run an excluded impl";
    // Whether the function captures without the exclusion.
    for (captures, body, needle) in [
        (true, "pub fn f(e: E, w: &mut Formatter<'_>) -> FmtResult { e.fmt(w) }", item),
        (
            true,
            "pub fn f(a: E, b: E, w: &mut Formatter<'_>) -> FmtResult {\n\
                 assert_eq!(a, b);\n\
                 a.fmt(w)\n\
             }",
            item,
        ),
        (
            true,
            "pub fn f(a: E, b: E) {\n\
                 assert_eq!(a, b);\n\
                 let _: fn(&E, &mut Formatter<'_>) -> FmtResult = <E as Debug>::fmt;\n\
             }",
            item,
        ),
        (
            true,
            "fn g<T: Debug + PartialEq>(a: T, b: T, w: &mut Formatter<'_>) -> FmtResult {\n\
                 assert_eq!(a, b);\n\
                 a.fmt(w)\n\
             }\n\
             pub fn f(a: E, b: E, w: &mut Formatter<'_>) -> FmtResult { g(a, b, w) }",
            item,
        ),
        (
            true,
            "pub fn f(a: E, b: E, w: &mut Formatter<'_>) -> FmtResult {\n\
                 let c = |a: E, b: E, w: &mut Formatter<'_>| { assert_eq!(a, b); a.fmt(w) };\n\
                 c(a, b, w)\n\
             }",
            item,
        ),
        (false, "pub fn f(r: Result<u8, E>) -> u8 { r.unwrap() }", bound),
        (false, "pub fn f(r: Result<u8, E>) -> u8 { r.expect(\"r\") }", bound),
        (false, "pub fn f(r: Result<E, u8>) -> u8 { r.unwrap_err() }", bound),
        (false, "pub fn f(e: E) { let _ = std::format!(\"{e:?}\"); }", bound),
        (
            false,
            "pub fn f(e: E, x: u8) -> bool {\n\
                 if x == 1 { panic!(\"{:?}\", e) }\n\
                 format_args!(\"{:?}\", e).as_str().is_some()\n\
             }",
            bound,
        ),
        (
            false,
            "pub fn f(e: E) -> usize { let d: &dyn Debug = &e; core::mem::size_of_val(d) }",
            "references `dyn core::fmt::Debug`",
        ),
    ] {
        for panic in ["--panic=abort", "--panic=unwind"] {
            let (_fixture, out) = capture(body, &["--scope=crate", panic]);
            assert_eq!(out.status.success(), captures, "{body}: {}", stdout(&out));
            let mut args = EXCLUDE_ALL.to_vec();
            args.push(panic);
            let (fixture, out) = capture(body, &args);
            assert_refused(body, &fixture, &out, needle);
        }
    }
}

/// An erased panic may only format a local type if the verified claim covers
/// every run. A `--concurrent` claim covers the threads of a harness, and no
/// claim covers a trait object of a downstream type. Here, `get` could then
/// return 2 and lead to the panic, although `One::get` never does.
#[test]
fn exclude_trait_refuses_erased_panics_that_the_claim_does_not_rule_out() {
    let source = |receiver: &str| {
        format!(
            "#[derive(Debug, PartialEq, Clone, Copy)]\n\
             pub enum E {{ A }}\n\
             pub trait Get {{ fn get(&self) -> u8; }}\n\
             pub struct One(pub u8);\n\
             impl Get for One {{ fn get(&self) -> u8 {{ 1 }} }}\n\
             pub fn get(from: &{receiver}, e: E) {{ if from.get() != 1 {{ panic!(\"{{e:?}}\") }} }}\n\
             pub fn eq(a: E, b: E) {{ assert_eq!(a, b); }}\n"
        )
    };
    for (receiver, concurrent, why) in [
        ("One", false, None),
        ("One", true, Some("a `--concurrent` claim only covers a harness")),
        ("dyn Get", false, Some("only covers trait objects of local types")),
    ] {
        for panic in ["--panic=abort", "--panic=unwind"] {
            let fixture = Capture::new(source(receiver).as_bytes());
            let mut command = fixture.command();
            command.args(EXCLUDE_ALL).arg(panic);
            if concurrent {
                command.arg("--concurrent");
            }
            let out = command.output().unwrap();
            let name = format!("{receiver}, concurrent: {concurrent}, {panic}");
            let Some(why) = why else {
                assert!(out.status.success(), "{name}: {}", stdout(&out));
                continue;
            };
            assert_refused(&name, &fixture, &out, why);
            let refused = status(&out)["unsupported"].as_array().unwrap().clone();
            let paths: Vec<_> = refused.iter().map(|item| item["path"].as_str().unwrap()).collect();
            assert_eq!(paths, ["get", "eq"], "{name}: {refused:?}");
        }
    }
}

/// A panic that formats a local type does not hide why the function is refused.
#[test]
fn exclude_trait_reports_the_same_refusals_as_without_it() {
    let source = "#[derive(PartialEq, Clone, Copy)]\n\
        pub enum E { A }\n\
        impl core::fmt::Debug for E {\n\
            fn fmt(&self, _: &mut core::fmt::Formatter<'_>) -> core::fmt::Result { Ok(()) }\n\
        }\n\
        pub fn f(a: E, b: E) -> u32 { assert_eq!(a, b); std::process::id() }\n";
    let reason = |args: &[&str]| {
        let fixture = Capture::new(source.as_bytes());
        let out = fixture.command().args(args).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{}", stdout(&out));
        let refused = status(&out)["unsupported"].as_array().unwrap().clone();
        let of_f: Vec<_> = refused.iter().filter(|item| item["path"] == "f").collect();
        assert_eq!(of_f.len(), 1, "{refused:?}");
        of_f[0]["reason"].as_str().unwrap().to_owned()
    };
    let excluded = reason(&EXCLUDE_ALL);
    assert!(excluded.contains("std::process::id"), "{excluded}");
    assert_eq!(excluded, reason(&["--scope=crate"]));
}

/// Trait associated constants of type `&'static [T]` capture as `.rodata`
/// slices whether a body names the impl directly or reaches it through a
/// monomorphized generic call.
#[test]
fn trait_static_slice_assoc_consts_capture_as_rodata_slices() {
    let source = br#"
pub trait Tables {
    const TABLE: &'static [u16];
    const VALUES: &'static [Value];
}
#[derive(Clone, Copy)]
pub struct Value { pub a: u16, pub b: u16 }
pub struct Fixed;
impl Tables for Fixed {
    const TABLE: &'static [u16] = &[10, 20, 30];
    const VALUES: &'static [Value] = &[Value { a: 1, b: 2 }];
}
pub fn second() -> u16 { <Fixed as Tables>::TABLE[1] }
pub fn value_b() -> u16 { <Fixed as Tables>::VALUES[0].b }
pub fn generic_len<T: Tables>() -> usize { T::TABLE.len() }
pub fn fixed_len() -> usize { generic_len::<Fixed>() }
"#;
    for (root, needle) in [
        ("second", "] 1 0 (some 3))"),
        ("value_b", "] 1 0 (some 1))"),
        ("fixed_len", "] 1 0 (some 3))"),
    ] {
        let fixture = Capture::new(source);
        let out = fixture.command().arg(format!("--select={root}")).output().unwrap();
        assert!(out.status.success(), "{root}: {}\n{}", stdout(&out), stderr(&out));
        let lean = fixture.lean_source();
        assert!(lean.contains(needle), "{root}: {lean}");
    }
}
