// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Static non-escaping closures, outgoing `extern "C"` stubs, and
//! entry/fallback ABI boundaries.

use crate::common::*;

#[test]
fn intrinsic_fallback_bodies_are_refused_in_selected_and_crate_scope() {
    // On normal crates, `#![feature(intrinsics)]` is refused before macro
    // expansion by the closed positive feature allowlist.
    let source = b"#![feature(intrinsics)]\n\
        #![allow(internal_features)]\n\
        #[rustc_intrinsic]\n\
        pub unsafe fn unreachable() -> ! { loop {} }\n";
    for scope in ["--select=unreachable", "--scope=crate"] {
        let fixture = Capture::new(source);
        let output = fixture.command().arg(scope).output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{scope}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{scope}: {failure}");
        assert!(
            failure.to_string().contains("#![feature(intrinsics)] is unsupported"),
            "{scope}: {failure}"
        );
        fixture.assert_no_capture_artifacts();
    }

    // Under `--stdlib-crate=core` (where `intrinsics` is in the pinned
    // allowlist), `extract::body` still refuses `#[rustc_intrinsic]` fallback
    // bodies directly: rustc lowers calls to `Unreachable`, so capturing the
    // benign loop fallback body would verify code no caller executes.
    let core_intrinsic = b"#![feature(no_core, lang_items, intrinsics)]\n\
        #![allow(internal_features)]\n\
        #![no_core]\n\
        #[lang = \"pointee_sized\"] pub trait PointeeSized {}\n\
        #[lang = \"meta_sized\"] pub trait MetaSized: PointeeSized {}\n\
        #[lang = \"sized\"] pub trait Sized: MetaSized {}\n\
        #[rustc_intrinsic]\n\
        pub unsafe fn unreachable() -> ! { loop {} }\n";
    let fixture = Capture::new(core_intrinsic);
    let output = fixture
        .command_with("core", true)
        .args(["--stdlib-crate=core", "--select=unreachable"])
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let failure = status(&output);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    assert!(failure.to_string().contains("intrinsic `unreachable` is unsupported"), "{failure}");
    fixture.assert_no_capture_artifacts();
}

#[test]
fn entry_conditions_outside_the_scalar_model_are_refused() {
    // Each selected body is otherwise admissible scalar MIR, so the refusal
    // must come from its entry condition (or the closed feature allowlist for
    // `c_variadic`, with `signature.c_variadic()` retained as defense in
    // depth).
    let refused_cases: &[(&str, &[u8], &str)] = &[
        (
            "generic",
            b"pub fn selected<T>(value: u64) -> u64 { value }\n",
            "generic functions require quantified instantiation obligations",
        ),
        (
            "extern_c",
            b"pub extern \"C\" fn selected(value: u64) -> u64 { value }\n",
            "only non-variadic Rust ABI functions are admitted",
        ),
        (
            "c_variadic",
            b"#![feature(c_variadic)]\n\
              pub unsafe extern \"C\" fn selected(value: i32, mut args: ...) -> i32 { value }\n",
            "#![feature(c_variadic)] is unsupported during capture",
        ),
    ];
    for (name, source, expected) in refused_cases {
        let fixture = Capture::new(source);
        let output = fixture.selected_command().output().unwrap();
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
fn profile_v2_admits_outgoing_extern_c_stubs_and_rejects_variadic_or_unwinding() {
    let ok_src = br#"#![no_std]
unsafe extern "C" {
    pub fn c_add_one(x: u32) -> u32;
}

unsafe extern "system" {
    pub fn sys_tag(x: u8) -> u8;
}

pub unsafe fn caller(x: u32, y: u8) -> u32 {
    let a = unsafe { c_add_one(x) };
    let b = unsafe { sys_tag(y) };
    a.wrapping_add(b as u32)
}
"#;
    let fixture = Capture::new(ok_src);
    let out = fixture
        .command()
        .arg("--scope=crate")
        .arg("--assume-stub=c_add_one")
        .arg("--assume-stub=sys_tag")
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    let json = fixture.manifest();
    let bodies = json["program"]["bodies"].as_array().unwrap();
    let c_stub =
        bodies.iter().find(|b| b["identity"].as_str().unwrap().contains("c_add_one")).unwrap();
    assert_eq!(c_stub["is_external"], true, "{c_stub}");
    assert_eq!(c_stub["abi"], serde_json::json!({"kind": "c", "unwind": false}), "{c_stub}");
    let lean_src = fixture.lean_source();
    assert!(lean_src.contains("Trusted.MirAst.AbiKind.c false"), "{lean_src}");

    // Negative: C-variadic and C-unwind extern fns stay refused even with
    // `--assume-stub`.
    for (name, src, flag, needle) in [
        (
            "variadic-extern-c",
            &b"#![no_std]\nunsafe extern \"C\" { pub fn v(x: u32, ...); }\npub fn p() {}\n"[..],
            "--assume-stub=v",
            "C-variadic",
        ),
        (
            "c-unwind-stub",
            &b"#![no_std]\nunsafe extern \"C-unwind\" { pub fn u(x: u32) -> u32; }\npub fn p() {}\n"[..],
            "--assume-stub=u",
            "only non-variadic Rust and non-unwinding",
        ),
    ] {
        let bad = Capture::new(src);
        let out = bad.command().arg("--scope=crate").arg(flag).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        let fail = status(&out);
        assert_eq!(fail["status"], "unsupported", "{name}: {fail}");
        let reason = fail["unsupported"]
            .as_array()
            .and_then(|arr| arr.first())
            .and_then(|entry| entry["reason"].as_str())
            .unwrap_or("");
        assert!(
            reason.contains(needle),
            "{name}: expected unsupported[0].reason containing {needle:?}, got {fail}"
        );
    }
}

#[test]
fn static_non_escaping_closures_lower_to_upvar_structs_and_direct_calls() {
    // Each closure is built and called in the body that defines it, with a
    // statically resolved `Fn*` call: `Fn::call` (`&C` environment),
    // `FnMut::call_mut` (`&mut C`), and `FnOnce::call_once` (`C` by value),
    // with zero, one, and two untupled arguments, and with owned upvars.
    for (name, src) in [
        (
            "fn-one-arg",
            &b"pub fn selected(y: u32) -> u32 {\n\
                   let f = move |x: u32| x.wrapping_add(y);\n\
                   f(3)\n\
               }\n"[..],
        ),
        (
            "fn-two-args",
            &b"pub fn selected(y: u32) -> u32 {\n\
                   let f = move |x: u32, z: u8| x.wrapping_add(y).wrapping_add(z as u32);\n\
                   f(3, 4)\n\
               }\n"[..],
        ),
        (
            "fn-zero-args-no-captures",
            &b"pub fn selected() -> u32 {\n\
                   let f = || 7u32;\n\
                   f()\n\
               }\n"[..],
        ),
        (
            "fn-mut-owned-state",
            &b"pub fn selected(y: u32) -> u32 {\n\
                   let mut acc = y;\n\
                   let mut f = move |x: u32| { acc = acc.wrapping_add(x); acc };\n\
                   let a = f(1);\n\
                   a.wrapping_add(f(2))\n\
               }\n"[..],
        ),
        (
            "fn-once-moves-owned-upvar",
            &b"pub struct S(pub u32);\n\
               pub fn selected(y: u32) -> u32 {\n\
                   let s = S(y);\n\
                   let f = move || { let t = s; t.0 };\n\
                   f()\n\
               }\n"[..],
        ),
        (
            "nested-closure-called-in-closure",
            &b"pub fn selected(y: u32) -> u32 {\n\
                   let f = move |x: u32| { let g = move |z: u32| z.wrapping_mul(2); g(x).wrapping_add(y) };\n\
                   f(5)\n\
               }\n"[..],
        ),
        (
            "by-reference-capture-fn",
            &b"pub fn selected(y: u32) -> u32 {\n\
                   let f = |x: u32| x.wrapping_add(y);\n\
                   f(3)\n\
               }\n"[..],
        ),
        (
            "by-reference-capture-fnmut",
            &b"pub fn selected(mut y: u32) -> u32 {\n\
                   let mut f = |x: u32| { y = y.wrapping_add(x); y };\n\
                   f(3)\n\
               }\n"[..],
        ),
        (
            "closure-captures-closure",
            &b"pub fn selected(y: u32) -> u32 {\n\
                   let g = move || y;\n\
                   let h = move || g();\n\
                   h()\n\
               }\n"[..],
        ),
        (
            "stored-in-tuple",
            &b"pub fn selected(y: u32) -> u32 {\n\
                   let p = (move || y, 1u8);\n\
                   (p.0)()\n\
               }\n"[..],
        ),
        (
            "in-a-generic-function",
            &b"fn mask<T: Copy>(_t: T, y: u32) -> u32 { let f = |x: u32| x ^ y; f(3) }\n\
               pub fn selected(y: u32) -> u32 { mask(1u8, y) ^ mask(true, y) }\n"[..],
        ),
        (
            "generic-hof-stores-closure-in-option",
            &b"fn call<F: Fn() -> u32>(f: F) -> u32 {\n\
                   let o = Some(f);\n\
                   if let Some(g) = &o { g() } else { 0 }\n\
               }\n\
               pub fn selected(y: u32) -> u32 {\n\
                   call(move || y)\n\
               }\n"[..],
        ),
    ] {
        let cap = Capture::new(src);
        let out = cap.selected_command().output().unwrap();
        assert!(out.status.success(), "{name}:\n{}\n{}", stdout(&out), stderr(&out));
        let manifest = cap.manifest();
        let bodies = manifest["program"]["bodies"].as_array().expect("bodies");
        let closure_bodies: Vec<_> = bodies
            .iter()
            .filter(|b| b["identity"].as_str().unwrap_or("").contains("{closure#"))
            .collect();
        assert!(!closure_bodies.is_empty(), "{name}: no closure body captured: {manifest}");
        // The closure body is captured as an ordinary callee, never a root.
        let selected = manifest["selected"].as_array().expect("selected");
        assert_eq!(selected.len(), 1, "{name}: {manifest}");
        // The call is lowered to a direct `call` terminator.
        let calls = bodies
            .iter()
            .flat_map(|b| b["blocks"].as_array().unwrap().iter())
            .filter(|blk| blk["terminator"]["kind"] == "call")
            .count();
        assert!(calls >= 1, "{name}: no direct call terminator: {manifest}");
        let lean = cap.lean_source();
        assert!(lean.contains("Trusted.MirAst.TerminatorKind.call"), "{name}: {lean}");
    }
}

#[test]
fn static_closures_admit_cross_trait_adapters_borrowing_fnonce_and_generic_hofs() {
    // Cross-trait `Fn` -> `FnMut` reborrows and drop-free `ClosureOnceShim`
    // (`Fn` -> `FnOnce`, `FnMut` -> `FnOnce`) lower via `ClosureTemps`
    // preludes directly to the closure body without new IR or Lean AST nodes.
    for (name, src) in [
        (
            "fn-called-via-fnmut",
            &b"#![feature(fn_traits, unboxed_closures)]\n\
               pub fn selected(y: u32) -> u32 {\n\
                   let mut f = move |x: u32| x.wrapping_add(y);\n\
                   core::ops::FnMut::call_mut(&mut f, (3,))\n\
               }\n"[..],
        ),
        (
            "fn-called-via-fnonce-shim",
            &b"#![feature(fn_traits, unboxed_closures)]\n\
               pub fn selected(y: u32) -> u32 {\n\
                   let f = move |x: u32| x.wrapping_add(y);\n\
                   core::ops::FnOnce::call_once(f, (3,))\n\
               }\n"[..],
        ),
        (
            "fnmut-called-via-fnonce-shim",
            &b"#![feature(fn_traits, unboxed_closures)]\n\
               pub fn selected(mut y: u32) -> u32 {\n\
                   let f = move |x: u32| { y = y.wrapping_add(x); y };\n\
                   core::ops::FnOnce::call_once(f, (3,))\n\
               }\n"[..],
        ),
        (
            "zero-capture-fn-via-fnonce-shim",
            &b"#![feature(fn_traits, unboxed_closures)]\n\
               pub fn selected() -> u32 {\n\
                   let f = || 7u32;\n\
                   core::ops::FnOnce::call_once(f, ())\n\
               }\n"[..],
        ),
    ] {
        let cap = Capture::new(src);
        let out = cap
            .selected_command()
            .arg("--panic=abort")
            .arg("--allow-unstable-feature=fn_traits")
            .arg("--allow-unstable-feature=unboxed_closures")
            .output()
            .unwrap();
        assert!(out.status.success(), "{name}:\n{}\n{}", stdout(&out), stderr(&out));
        let manifest = cap.manifest();
        let bodies = manifest["program"]["bodies"].as_array().expect("bodies");
        assert!(
            bodies.iter().any(|b| b["identity"].as_str().unwrap_or("").contains("{closure#")),
            "{name}: missing closure body: {manifest}"
        );
    }

    // Borrowing `FnOnce` upvars (including `&usize`, `&[u8]`, `&mut u32`) and
    // monomorphized crate-local generic HOF closure passing (`map_split`-style
    // over `&[u8]` and `&mut [u8]`, plus cross-trait HOF adapters) capture
    // end-to-end with span-free `{closure@<path>}` instance identities.
    for (name, src, expect_mono_identity) in [
        (
            "fnonce-direct-borrowing-upvar",
            &b"pub struct Token(pub usize);\n\
               pub fn selected(s: &[u8], mid: usize) -> usize {\n\
                   let tok = Token(1);\n\
                   let f = |x: &[u8]| {\n\
                       let t = tok;\n\
                       x.len().wrapping_add(mid).wrapping_add(t.0)\n\
                   };\n\
                   f(s)\n\
               }\n"[..],
            false,
        ),
        (
            "map-split-style-shared-slice",
            &b"fn map_split_local<'a, F>(slice: &'a [u8], f: F) -> (&'a [u8], &'a [u8])\n\
               where\n\
                   F: FnOnce(&'a [u8]) -> (&'a [u8], &'a [u8]),\n\
               {\n\
                   f(slice)\n\
               }\n\
               pub fn selected<'a>(slice: &'a [u8], mid: usize) -> (&'a [u8], &'a [u8]) {\n\
                   map_split_local(slice, |s| s.split_at(mid))\n\
               }\n"[..],
            true,
        ),
        (
            "map-split-style-mut-slice",
            &b"fn map_split_mut_local<'a, F>(\n\
                   slice: &'a mut [u8],\n\
                   f: F,\n\
               ) -> (&'a mut [u8], &'a mut [u8])\n\
               where\n\
                   F: FnOnce(&'a mut [u8]) -> (&'a mut [u8], &'a mut [u8]),\n\
               {\n\
                   f(slice)\n\
               }\n\
               pub fn selected<'a>(\n\
                   slice: &'a mut [u8],\n\
                   mid: usize,\n\
               ) -> (&'a mut [u8], &'a mut [u8]) {\n\
                   map_split_mut_local(slice, |s| s.split_at_mut(mid))\n\
               }\n"[..],
            true,
        ),
        (
            "map-split-wrapper-struct-and-trait",
            &b"pub struct LocalRef<'a>(&'a [u8]);\n\
               impl<'a> LocalRef<'a> {\n\
                   fn map_split<F>(self, f: F) -> (Self, Self)\n\
                   where\n\
                       F: FnOnce(&'a [u8]) -> (&'a [u8], &'a [u8]),\n\
                   {\n\
                       let (l, r) = f(self.0);\n\
                       (LocalRef(l), LocalRef(r))\n\
                   }\n\
               }\n\
               pub fn selected<'a>(r: LocalRef<'a>, mid: usize) -> (LocalRef<'a>, LocalRef<'a>) {\n\
                   r.map_split(|s| s.split_at(mid))\n\
               }\n"[..],
            true,
        ),
        (
            "generic-hof-fn-and-fnmut-via-adapters",
            &b"fn apply_fn<F: Fn(u32) -> u32>(f: &F, x: u32) -> u32 { f(x) }\n\
               fn apply_mut<F: FnMut(u32) -> u32>(f: &mut F, x: u32) -> u32 { f(x) }\n\
               fn apply_once<F: FnOnce(u32) -> u32>(f: F, x: u32) -> u32 { f(x) }\n\
               pub fn selected(y: u32) -> u32 {\n\
                   let mut f = move |x: u32| x.wrapping_add(y);\n\
                   let a = apply_fn(&f, 1);\n\
                   let b = apply_mut(&mut f, 2);\n\
                   let c = apply_once(f, 3);\n\
                   a.wrapping_add(b).wrapping_add(c)\n\
               }\n"[..],
            true,
        ),
        (
            "generic-hof-fnmut-via-fnonce",
            &b"fn apply_once<F: FnOnce(u32) -> u32>(f: F, x: u32) -> u32 { f(x) }\n\
               pub fn selected(mut y: u32) -> u32 {\n\
                   let f = move |x: u32| { y = y.wrapping_add(x); y };\n\
                   apply_once(f, 4)\n\
               }\n"[..],
            true,
        ),
    ] {
        let cap = Capture::new(src);
        let out = cap.selected_command().arg("--panic=abort").output().unwrap();
        assert!(out.status.success(), "{name}:\n{}\n{}", stdout(&out), stderr(&out));
        let manifest = cap.manifest();
        let bodies = manifest["program"]["bodies"].as_array().expect("bodies");
        assert!(
            bodies.iter().any(|b| b["identity"].as_str().unwrap_or("").contains("{closure#")),
            "{name}: missing closure body: {manifest}"
        );
        if expect_mono_identity {
            let mono_ids: Vec<&str> = bodies
                .iter()
                .filter_map(|b| b["identity"].as_str())
                .filter(|id| id.contains("{closure@"))
                .collect();
            assert!(!mono_ids.is_empty(), "{name}: missing instantiated HOF body: {manifest}");
            for id in mono_ids {
                assert!(!id.contains(".rs:"), "{name}: instance identity leaked source span: {id}");
                assert!(
                    id.contains("{closure@selected::{closure#"),
                    "{name}: expected span-free closure def path in {id}"
                );
            }
        }
    }
}

#[test]
fn generic_parent_closures_use_their_own_instantiation() {
    let src = br#"
        pub trait Width { fn fixed_width() -> Option<usize>; }
        impl Width for u64 { fn fixed_width() -> Option<usize> { Some(8) } }
        impl Width for u8 { fn fixed_width() -> Option<usize> { Some(1) } }
        pub fn generic<K: Width>(n: usize) -> usize {
            let f = move || match K::fixed_width() { Some(w) => w * n, None => 0 };
            f()
        }
    "#;
    for flags in [&[][..], &["--experimental-tree-borrows"][..]] {
        let cap = Capture::new(src);
        let out = cap
            .command()
            .args(flags)
            .arg("--panic=abort")
            .arg("--instantiate")
            .arg(r#"{"path":"generic","args":["u64"]}"#)
            .arg("--instantiate")
            .arg(r#"{"path":"generic","args":["u8"]}"#)
            .output()
            .unwrap();
        assert!(out.status.success(), "{flags:?}: {}\n{}", stdout(&out), stderr(&out));
        let manifest = cap.manifest();
        let bodies = manifest["program"]["bodies"].as_array().unwrap();
        let callee = |body: &serde_json::Value| {
            let calls: Vec<_> = body["blocks"]
                .as_array()
                .unwrap()
                .iter()
                .map(|bb| &bb["terminator"])
                .filter(|term| term["kind"] == "call")
                .collect();
            assert_eq!(calls.len(), 1, "{body}");
            &bodies[calls[0]["callee"].as_u64().unwrap() as usize]
        };
        assert_eq!(manifest["selected"].as_array().unwrap().len(), 2);
        let mut environments = Vec::new();
        for ty in ["u64", "u8"] {
            let id = format!("rust-path-v1::generic::<{ty}>");
            let parent = bodies.iter().find(|b| b["identity"] == id).unwrap();
            let closure = callee(parent);
            assert_eq!(closure["identity"], format!("{id}::{{closure#0}}"), "{manifest}");
            let implementation = callee(closure);
            assert_eq!(
                implementation["identity"],
                format!("rust-path-v1::<{ty} as Width>::fixed_width"),
                "{manifest}"
            );
            environments.push(&closure["local_tys"][1]);
        }
        // Both environments store just one usize. Their nominal types
        // must still differ so callers cannot exchange the two bodies.
        assert_ne!(environments[0], environments[1], "{manifest}");
    }

    // At crate scope, only the default profile captures the closure with each
    // instance of its parent (`generic_items::*`).
    for mode in ["--experimental-tree-borrows", "--concurrent"] {
        let cap = Capture::new(src);
        let out = cap.command().args(["--scope=crate", "--panic=abort", mode]).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{out:?}");
        let fail = status(&out);
        assert!(fail.to_string().contains("require a concrete parent instance"), "{fail}");
        cap.assert_no_capture_artifacts();
    }
}

#[test]
fn generic_parent_closure_survives_a_generic_fn_once_adapter() {
    let cap = Capture::new(
        br#"
            fn apply<F: FnOnce() -> usize>(f: F) -> usize { f() }
            fn helper<const N: usize>(x: usize) -> usize { apply(move || N + x) }
            pub fn selected(x: usize) -> usize { helper::<7>(x) + helper::<13>(x) }
        "#,
    );
    let out = cap.selected_command().arg("--panic=abort").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = cap.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    for n in [7, 13] {
        let path = format!("helper::<{n}>::{{closure#0}}");
        let ids = || bodies.iter().map(|b| b["identity"].as_str().unwrap());
        assert!(ids().any(|id| id.ends_with(&path)), "{manifest}");
        assert!(ids().any(|id| id.contains(&format!("apply::<{{closure@{path}}}>"))), "{manifest}");
    }
}

#[test]
fn static_closures_admit_whole_crate_scope_when_their_function_is_captured() {
    let cap = Capture::new(
        b"pub fn selected(y: u32) -> u32 {\n\
              let f = move |x: u32| x.wrapping_add(y);\n\
              f(3)\n\
          }\n\
          pub fn unused_closure() -> u32 {\n\
              let _f = || 9u32;\n\
              1\n\
          }\n",
    );
    let out = cap.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = cap.manifest();
    let census = manifest["census"].as_array().expect("census");
    let closures: Vec<_> = census.iter().filter(|item| item["kind"] == "Closure").collect();
    assert_eq!(closures.len(), 2, "{manifest}");
    for item in closures {
        assert_eq!(item["required"], true, "{item}");
    }
    // Every admitted closure body, called or not, is captured and audited.
    let bodies = manifest["program"]["bodies"].as_array().expect("bodies");
    for identity in ["selected::{closure#0}", "unused_closure::{closure#0}"] {
        assert!(
            bodies.iter().any(|b| b["identity"].as_str().unwrap_or("").ends_with(identity)),
            "missing captured closure body {identity}: {manifest}"
        );
    }

    // An uncalled closure body is still audited: inline assembly in it is
    // refused even though no captured body calls it.
    let asm = Capture::new(
        b"pub fn selected() -> u32 {\n\
              let _f = || unsafe { core::arch::asm!(\"nop\") };\n\
              1\n\
          }\n",
    );
    let out = asm.command().arg("--scope=crate").arg("--panic=abort").output().unwrap();
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let fail = status(&out);
    assert_eq!(fail["status"], "unsupported", "{fail}");
    assert!(fail.to_string().to_lowercase().contains("asm"), "{fail}");
    assert!(
        fail["unsupported"]
            .as_array()
            .expect("unsupported obligations")
            .iter()
            .any(|item| item["path"] == "selected::{closure#0}"
                && item["reason"].as_str().unwrap_or("").to_lowercase().contains("asm")),
        "{fail}"
    );
    asm.assert_no_capture_artifacts();
}

#[test]
fn closures_inside_stubbed_functions_stay_uncaptured_in_whole_crate_scope() {
    // A stubbed function's closures are body-internal children of the stub:
    // neither the admitted static closure nor the by-reference one (which
    // would be refused if captured) enters `program.bodies`.
    let cap = Capture::new(
        b"pub fn stubbed(y: u32) -> u32 {\n\
              let f = move |x: u32| x.wrapping_add(y);\n\
              let g = |x: u32| x.wrapping_add(y);\n\
              f(1).wrapping_add(g(2))\n\
          }\n\
          pub fn selected() -> u32 {\n\
              1\n\
          }\n",
    );
    let out = cap.command().args(["--scope=crate", "--assume-stub=stubbed"]).output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = cap.manifest();
    let bodies = manifest["program"]["bodies"].as_array().expect("bodies");
    assert!(
        !bodies.iter().any(|b| b["identity"].as_str().unwrap_or("").contains("{closure#")),
        "closures of a stubbed function must not be captured: {manifest}"
    );
    let census = manifest["census"].as_array().expect("census");
    for item in census.iter().filter(|item| item["kind"] == "Closure") {
        assert_eq!(item["selected"], false, "{item}");
    }
}

#[test]
fn closure_argument_tuples_must_be_fresh_temporaries() {
    // A tuple passed through an explicit `Fn*` call must be a fresh
    // temporary built by a tuple aggregate in the call's block; a tuple local
    // (here one whose field address is taken) moved into the call's
    // temporary is refused outside the default profile. No pointer reaches
    // that temporary, so the default profile, which also captures the bodies of
    // library functions, admits it.
    let bad = Capture::new(
        b"#![feature(fn_traits, unboxed_closures)]\n\
          pub struct S(pub u32);\n\
          pub fn selected() -> u32 {\n\
              let k = S(2);\n\
              let f = move |x: S| { let k = k; x.0.wrapping_add(k.0) };\n\
              let mut t = (S(1),);\n\
              let p = &raw mut t.0;\n\
              let _ = p;\n\
              core::ops::FnOnce::call_once(f, t)\n\
          }\n",
    );
    let run = |mode: &[&str]| {
        bad.selected_command()
            .arg("--panic=abort")
            .arg("--allow-unstable-feature=fn_traits")
            .arg("--allow-unstable-feature=unboxed_closures")
            .args(mode)
            .output()
            .unwrap()
    };
    let out = run(&["--experimental-tree-borrows"]);
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let fail = status(&out);
    assert_eq!(fail["status"], "unsupported", "{fail}");
    assert!(fail.to_string().contains("is not built in the call's block"), "{fail}");
    bad.assert_no_capture_artifacts();
    let out = run(&[]);
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let kinds = body_terminator_kinds(&bad.manifest(), "rust-path-v1::selected");
    assert_eq!(kinds.iter().filter(|k| *k == "call").count(), 1, "{kinds:?}");
}

/// A caller can run a closure that a selected function returns, and no command
/// line can select the closure. So its body is captured with the function,
/// wherever it is in the result.
#[test]
fn a_selected_function_brings_the_closures_that_it_returns() {
    for source in [
        &b"pub fn selected(y: u32) -> impl Fn(u32) -> u32 { move |x| x ^ y }\n"[..],
        b"pub fn selected(y: u32) -> Option<impl Fn(u32) -> u32> { Some(move |x| x ^ y) }\n",
        b"pub fn selected(y: u32) -> (u8, impl Fn(u32) -> u32) { (0, move |x| x ^ y) }\n",
        b"pub struct Held<F> { pub f: F }\n\
          pub fn selected(y: u32) -> Held<impl Fn(u32) -> u32> { Held { f: move |x| x ^ y } }\n",
    ] {
        let fixture = Capture::new(source);
        let out = fixture.selected_command().arg("--panic=abort").output().unwrap();
        assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
        let closure = "rust-path-v1::selected::{closure#0}";
        assert_eq!(body_terminator_kinds(&fixture.manifest(), closure), ["ret"]);
    }
    let fixture = Capture::new(
        b"fn shift<T: Copy>(y: T) -> impl Fn(T) -> (T, T) { move |x| (x, y) }\n\
          pub fn selected(y: u32) -> impl Fn(u32) -> (u32, u32) { shift(y) }\n",
    );
    let out = fixture.selected_command().arg("--panic=abort").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let closure = "rust-path-v1::shift::<u32>::{closure#0}";
    assert_eq!(body_terminator_kinds(&fixture.manifest(), closure), ["ret"]);

    let fixture = Capture::new(
        b"pub fn selected() -> impl Fn() { || unsafe { core::arch::asm!(\"nop\") } }\n",
    );
    let out = fixture.selected_command().arg("--panic=abort").output().unwrap();
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let refused = &status(&out)["unsupported"][0];
    assert_eq!(refused["path"], "selected::{closure#0}", "{refused}");
    assert!(refused["reason"].as_str().unwrap().contains("asm!"), "{refused}");
    fixture.assert_no_capture_artifacts();
}

/// A caller can run a function item that a selected function returns, as an
/// `impl Fn`. The type of the result names the function, wherever it is in
/// there. So the body that a call runs is captured with the selected function.
#[test]
fn a_selected_function_brings_the_function_items_that_it_returns() {
    const ITEMS: &str = "
        pub trait Look { fn look(&self) -> u8; fn twice(&self) -> u8 { self.look() ^ 1 } }
        pub struct A(pub u8);
        impl Look for A { fn look(&self) -> u8 { self.0 } }
        pub struct Held<F> { pub f: F }
        fn flip(x: u8) -> u8 { x ^ 1 }
        fn id<T>(x: T) -> T { x }
        fn inner() -> impl Fn(u8) -> u8 { flip }
    ";
    let select = |function: &str| {
        let source = format!("{ITEMS} pub fn selected{function}\n");
        let fixture = Capture::new(source.as_bytes());
        let out = fixture.selected_command().arg("--panic=abort").output().unwrap();
        (fixture, out)
    };
    let look = "<A as Look>::look";
    for (function, brought) in [
        ("() -> impl Fn(u8) -> u8 { flip }", &["flip"][..]),
        ("() -> Option<impl Fn(u8) -> u8> { Some(flip) }", &["flip"]),
        ("() -> (u8, impl Fn(u8) -> u8) { (0, flip) }", &["flip"]),
        ("() -> Held<impl Fn(u8) -> u8> { Held { f: flip } }", &["flip"]),
        ("() -> impl Fn(u8) -> u8 { inner() }", &["inner", "flip"]),
        ("() -> impl Fn(u16) -> u16 { id::<u16> }", &["id::<u16>"]),
        ("() -> impl Fn(&A) -> u8 { <A as Look>::look }", &[look]),
        ("() -> impl Fn(&A) -> u8 { <A as Look>::twice }", &["<A as Look>::twice", look]),
        ("(v: &[A]) -> impl Iterator<Item = u8> + '_ { v.iter().map(A::look) }", &[look]),
        // A constructor builds a value, and everyone can name a function of the
        // standard library.
        ("() -> impl Fn(u8) -> A { A }", &[]),
        ("() -> impl Fn(u8) -> u32 { u8::count_ones }", &[]),
    ] {
        let (fixture, out) = select(function);
        assert!(out.status.success(), "{function}: {}\n{}", stdout(&out), stderr(&out));
        let manifest = fixture.manifest();
        let bodies = manifest["program"]["bodies"].as_array().unwrap();
        let got: Vec<_> = bodies.iter().map(|body| body["identity"].as_str().unwrap()).collect();
        let want: Vec<_> = core::iter::once("selected")
            .chain(brought.iter().copied())
            .map(|name| format!("rust-path-v1::{name}"))
            .collect();
        assert_eq!(got, want, "{function}");
    }

    for (items, function, path, reason) in [
        (
            "fn stop(_: u8) { unsafe { core::arch::asm!(\"nop\") } }",
            "() -> impl Fn(u8) { stop }",
            "stop",
            "asm!",
        ),
        (
            "unsafe extern \"C\" { safe fn outside(x: u8); }",
            "() -> impl Copy { outside }",
            "outside",
            "lacks an extractable callable MIR body",
        ),
        // `drop` runs the drop glue of `A`.
        (
            "",
            "() -> impl Fn(A) { core::mem::drop::<A> }",
            "selected",
            "the function item `core::mem::drop` with a type argument from outside core and alloc",
        ),
        (
            "",
            "() -> impl Fn(Vec<A>) { core::mem::drop::<Vec<A>> }",
            "selected",
            "the function item `core::mem::drop` with a type argument from outside core and alloc",
        ),
        // No type names what the block owns.
        (
            "",
            "() -> impl Copy { let f = core::mem::drop; loop { return f; f(async {}) } }",
            "selected",
            "the function item `core::mem::drop` with a type argument from outside core and alloc",
        ),
        (
            "",
            "() -> impl Fn() -> std::time::Instant { std::time::Instant::now }",
            "selected",
            "which is no function of core or alloc",
        ),
    ] {
        let (fixture, out) = select(&format!("{function} {items}"));
        assert_eq!(out.status.code(), Some(1), "{function}: {out:?}");
        let refused = &status(&out)["unsupported"][0];
        assert_eq!(refused["path"], path, "{function}: {refused}");
        assert!(refused["reason"].as_str().unwrap().contains(reason), "{function}: {refused}");
        fixture.assert_no_capture_artifacts();
    }
}

/// In the default profile, a closure may be a part of an argument or of the
/// result of a captured function.
/// `closures_that_escape_or_leave_the_admitted_fragment_fail_closed` tests that
/// the other modes refuse this.
#[test]
fn the_default_profile_passes_closures_between_functions() {
    for source in [
        &b"pub fn selected(y: u32) -> impl Fn(u32) -> u32 {\n\
               move |x| x.wrapping_add(y)\n\
           }\n"[..],
        b"fn id<F>(f: F) -> F { f }\n\
          pub fn selected(y: u32) -> u32 {\n\
              let g = id(move || y);\n\
              g()\n\
          }\n",
        b"fn call<F: Fn() -> u32>(p: (F, u8)) -> u32 { (p.0)() }\n\
          pub fn selected(y: u32) -> u32 {\n\
              call((move || y, 1))\n\
          }\n",
    ] {
        let fixture = Capture::new(source);
        let out = fixture.selected_command().arg("--panic=abort").output().unwrap();
        assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
        compile_captured_lean_if_trusted_sources_present(&fixture.output.join("Captured.lean"));
    }
}

#[test]
fn closures_that_escape_or_leave_the_admitted_fragment_fail_closed() {
    for (name, src, needle) in [
        (
            "by-reference-capture-fn",
            &b"pub fn selected(y: u32) -> u32 {\n\
                   let f = |x: u32| x.wrapping_add(y);\n\
                   f(3)\n\
               }\n"[..],
            "by-reference or raw-pointer upvars are unsupported for Fn closures",
        ),
        (
            "by-reference-capture-fnmut",
            &b"pub fn selected(mut y: u32) -> u32 {\n\
                   let mut f = |x: u32| { y = y.wrapping_add(x); y };\n\
                   f(3)\n\
               }\n"[..],
            "by-reference or raw-pointer upvars are unsupported for FnMut closures",
        ),
        (
            "raw-pointer-capture-fn",
            &b"pub fn selected(p: *const u32) -> bool {\n\
                   let f = move || p.is_null();\n\
                   f()\n\
               }\n"[..],
            "by-reference or raw-pointer upvars are unsupported for Fn closures",
        ),
        (
            "escapes-into-external-call",
            &b"pub fn selected(y: usize) -> [usize; 2] {\n\
                   core::array::from_fn(move |x| x.wrapping_add(y))\n\
               }\n"[..],
            "closure value escapes into a call",
        ),
        (
            "returned-closure",
            &b"pub fn selected(y: u32) -> impl Fn(u32) -> u32 {\n\
                   move |x| x.wrapping_add(y)\n\
               }\n"[..],
            "returning a closure",
        ),
        (
            "fn-pointer-coercion",
            &b"pub fn selected() -> u32 {\n\
                   let f: fn(u32) -> u32 = |x| x.wrapping_add(1);\n\
                   f(3)\n\
               }\n"[..],
            "closure value escapes through",
        ),
        (
            "dyn-fn-coercion",
            &b"pub fn selected() -> u32 {\n\
                   let c = |x: u32| x.wrapping_add(1);\n\
                   let f: &dyn Fn(u32) -> u32 = &c;\n\
                   f(3)\n\
               }\n"[..],
            "closure value escapes through",
        ),
        (
            "stored-in-tuple",
            &b"pub fn selected(y: u32) -> u32 {\n\
                   let p = (move || y, 1u8);\n\
                   (p.0)()\n\
               }\n"[..],
            "holds a closure inside another type",
        ),
        (
            "generic-hof-returns-closure",
            &b"fn id<F>(f: F) -> F { f }\n\
               pub fn selected(y: u32) -> u32 {\n\
                   let g = id(move || y);\n\
                   g()\n\
               }\n"[..],
            "closure value escapes into a call",
        ),
        (
            "generic-hof-wraps-closure-in-option",
            &b"fn wrap<F>(f: F) -> bool {\n\
                   let o = Some(f);\n\
                   o.is_some()\n\
               }\n\
               pub fn selected(y: u32) -> bool {\n\
                   wrap(move || y)\n\
               }\n"[..],
            "holds a closure inside another type",
        ),
        (
            "argument-holds-closure",
            &b"fn call<F: Fn() -> u32>(p: (F, u8)) -> u32 { (p.0)() }\n\
               pub fn selected(y: u32) -> u32 {\n\
                   call((move || y, 1))\n\
               }\n"[..],
            "holds a closure inside another type",
        ),
        (
            "generic-hof-diverging-call",
            &b"fn diverge<F: FnOnce()>(f: F) -> ! {\n\
                   let _ = f;\n\
                   loop {}\n\
               }\n\
               pub fn selected(y: u32) -> ! {\n\
                   diverge(move || { let _ = y; })\n\
               }\n"[..],
            "closure value escapes into a call",
        ),
        (
            "closure-captures-closure",
            &b"pub fn selected(y: u32) -> u32 {\n\
                   let g = move || y;\n\
                   let h = move || g();\n\
                   h()\n\
               }\n"[..],
            "closures capturing closures are unsupported",
        ),
        (
            "closure-with-drop-glue",
            &b"extern crate alloc;\n\
               pub fn selected() -> usize {\n\
                   let v = alloc::vec::Vec::<u8>::new();\n\
                   let f = move || v.len();\n\
                   f()\n\
               }\n"[..],
            "closures with drop glue are unsupported",
        ),
        (
            "drop-glue-in-generic-closure",
            &b"extern crate alloc;\n\
               fn helper<T>(t: T) -> usize { let f = move || core::mem::size_of_val(&t); f() }\n\
               pub fn selected() -> usize { helper(alloc::vec::Vec::<u8>::new()) }\n"[..],
            "closures with drop glue are unsupported",
        ),
    ] {
        let bad = Capture::new(src);
        // The default profile captures these, as
        // `static_non_escaping_closures_lower_to_upvar_structs_and_direct_calls`
        // and `the_default_profile_passes_closures_between_functions` test.
        let modes: &[&[&str]] = match name {
            "by-reference-capture-fn"
            | "by-reference-capture-fnmut"
            | "stored-in-tuple"
            | "returned-closure"
            | "generic-hof-returns-closure"
            | "generic-hof-wraps-closure-in-option"
            | "argument-holds-closure"
            | "closure-captures-closure" => &[&["--experimental-tree-borrows"], &["--concurrent"]],
            _ => &[&[]],
        };
        for mode in modes {
            // Under `-Cpanic=abort` a captured `Vec` adds no cleanup block, so
            // the closure type itself is what is refused.
            let bad_out =
                bad.selected_command().arg("--panic=abort").args(*mode).output().unwrap();
            assert_eq!(bad_out.status.code(), Some(1), "{name}: {bad_out:?}");
            let fail = status(&bad_out);
            assert_eq!(fail["status"], "unsupported", "{name}: {fail}");
            assert!(fail.to_string().contains(needle), "{name}: expected {needle:?} in {fail}");
            bad.assert_no_capture_artifacts();
        }
    }

    // Under `--experimental-tree-borrows`, `core::cell::Cell<u32>` is admitted
    // as a standalone local in `selected`, so `closure_ty`'s `!Freeze` check is
    // what rejects capturing it inside a closure.
    let tb_bad = Capture::new(
        b"pub fn selected(y: u32) -> u32 {\n\
              let c = core::cell::Cell::new(y);\n\
              let f = move || c.get();\n\
              f()\n\
          }\n",
    );
    let tb_out = tb_bad
        .selected_command()
        .arg("--experimental-tree-borrows")
        .arg("--panic=abort")
        .output()
        .unwrap();
    assert_eq!(tb_out.status.code(), Some(1), "interior-mutable-closure: {tb_out:?}");
    let tb_fail = status(&tb_out);
    assert_eq!(tb_fail["status"], "unsupported", "interior-mutable-closure: {tb_fail}");
    assert!(
        tb_fail.to_string().contains("interior-mutable closures are unsupported"),
        "interior-mutable-closure: unexpected {tb_fail}"
    );
    tb_bad.assert_no_capture_artifacts();
}

/// Specifications may name the id of a captured type, so code elsewhere in the
/// crate must not change it.
#[test]
fn unrelated_items_keep_the_id_of_a_type_with_a_closure() {
    let source = "pub fn selected(y: u32) -> u32 {\n\
                      let f = Some(move |x: u32| x ^ y);\n\
                      match f { Some(f) => f(1), None => 0 }\n\
                  }\n";
    let other = "pub struct Other(u8);\n\
                 pub fn other() -> u32 { let one = || 1; one() }\n";
    let [alone, after_other] = [source.to_owned(), format!("{other}{source}")].map(|source| {
        let fixture = Capture::new(source.as_bytes());
        let out = fixture.selected_command().arg("--panic=abort").output().unwrap();
        assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
        let manifest = fixture.manifest();
        let bodies = manifest["program"]["bodies"].as_array().unwrap();
        let selected = bodies.iter().find(|b| b["identity"] == "rust-path-v1::selected").unwrap();
        selected["local_tys"].clone()
    });
    assert_eq!(alone, after_other);
}

/// Profile v2 captures concrete `FnDef` values (1-aligned ZSTs) and non-null
/// 64-bit `FnPtr` values: parameters, returns, struct/array/tuple fields,
/// `Option<fn(...)>` null-niche payloads (including `fn(&u8)` / `fn(*const u8)`
/// signatures), transmutes of a `FnPtr` to the same type or to its bits, and
/// equal-typed comparisons (`==`, `!=`, `<`, `<=`, `>`, `>=`), while
/// unsupported casts (`FnPtrToPtr`, raw-ptr/fn-ptr transmutes) stay refused
/// fail-closed.
///
/// Safe code can call every function pointer that it has. So capture also
/// refuses one that a transmute makes out of something else or gives another
/// signature, also in a constant, and a function that could return one which it
/// has read through a raw pointer.
#[test]
fn profile_v2_captures_fndef_and_fnptr() {
    let source = b"
use core::num::NonZero;

fn target() {}

pub struct Holder {
    pub f: fn(),
    pub opt: Option<fn(&u8) -> *const u8>,
}

pub fn selected(
    f: fn(),
    g: fn(),
    opt: Option<fn(&u8) -> *const u8>,
) -> (bool, Holder) {
    let z = target;
    let _z2 = z;
    let _sz = core::mem::size_of_val(&z);
    let h = Holder { f, opt };
    let eq = f == g && f <= g && !(f != g && f > g);
    let _nz: NonZero<usize> = unsafe { core::mem::transmute(f) };
    let _f2: fn() = unsafe { core::mem::transmute(f) };
    let _opt2: Option<fn()> = unsafe { core::mem::transmute::<Option<fn()>, _>(Some(f)) };
    let _r: &fn() = unsafe { core::mem::transmute::<&fn(), _>(&h.f) };
    (eq, h)
}
";
    let fixture = Capture::new(source);
    let out = fixture.selected_command().output().unwrap();
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    assert_eq!(status(&out)["status"], "captured");
    let lean = fixture.lean_source();
    assert!(lean.contains("Trusted.MirAst.MirTy.fnDef"), "{lean}");
    assert!(lean.contains("Trusted.MirAst.MirTy.fnPtr"), "{lean}");
    assert!(lean.contains("Trusted.MirAst.CastKind.transmute"), "{lean}");

    for (name, bad_src, needle) in [
        (
            "fn_ptr_to_raw_ptr",
            "pub fn selected(f: fn()) -> *const () { f as *const () }\n",
            "FnPtrToPtr",
        ),
        (
            "transmute_raw_ptr_to_fnptr",
            "pub fn selected(p: *const u8) -> fn() { unsafe { core::mem::transmute(p) } }\n",
            "unsupported cast Transmute",
        ),
        (
            "transmute_fnptr_to_raw_ptr",
            "pub fn selected(f: fn()) -> *const u8 { unsafe { core::mem::transmute(f) } }\n",
            "unsupported cast Transmute",
        ),
        (
            "transmute_usize_to_fnptr",
            "pub fn selected(n: usize) -> fn() -> u8 { unsafe { core::mem::transmute(n) } }\n",
            "it makes a function pointer",
        ),
        (
            "transmute_nonzero_to_fnptr",
            "pub fn selected(n: core::num::NonZero<usize>) -> fn() {\n\
                 unsafe { core::mem::transmute(n) }\n\
             }\n",
            "it makes a function pointer",
        ),
        (
            "transmute_usize_to_optional_fnptr",
            "pub fn selected(n: usize) -> Option<fn()> { unsafe { core::mem::transmute(n) } }\n",
            "it makes a function pointer",
        ),
        (
            "transmute_words_to_fnptrs",
            "pub fn selected(n: [usize; 2]) -> [fn(); 2] { unsafe { core::mem::transmute(n) } }\n",
            "it makes a function pointer",
        ),
        (
            "transmute_ref_to_fnptr",
            "pub fn selected(n: &usize) -> &fn() { unsafe { core::mem::transmute(n) } }\n",
            "it makes a function pointer",
        ),
        (
            "transmute_slice_to_fnptrs",
            "pub fn selected(n: &[usize]) -> &[fn()] { unsafe { core::mem::transmute(n) } }\n",
            "it makes a function pointer",
        ),
        (
            "transmute_fnptr_to_other_signature",
            "pub fn selected(f: fn()) -> fn(u32) -> u32 { unsafe { core::mem::transmute(f) } }\n",
            "with that signature",
        ),
        (
            "transmute_unsafe_fnptr_to_safe",
            "pub fn selected(f: unsafe fn()) -> fn() { unsafe { core::mem::transmute(f) } }\n",
            "with that signature",
        ),
        (
            "transmute_ref_to_fnptr_of_other_signature",
            "pub fn selected(f: &fn()) -> &fn(u32) { unsafe { core::mem::transmute(f) } }\n",
            "with that signature",
        ),
        (
            "constant_of_other_signature",
            "fn target() {}\n\
             const F: fn(u32) = unsafe { core::mem::transmute(target as fn()) };\n\
             pub fn selected() -> fn(u32) { F }\n",
            "another signature",
        ),
        (
            "constant_of_other_abi",
            "fn target() {}\n\
             const F: extern \"C\" fn() = unsafe { core::mem::transmute(target as fn()) };\n\
             pub fn selected() -> extern \"C\" fn() { F }\n",
            "another signature",
        ),
        (
            "safe_constant_of_unsafe_fn",
            "unsafe fn target() {}\n\
             const F: fn() = unsafe { core::mem::transmute(target as unsafe fn()) };\n\
             pub fn selected() -> fn() { F }\n",
            "another signature",
        ),
        (
            "read_fnptr_through_raw_ptr",
            "pub fn selected(n: usize) -> fn() -> u8 {\n\
                 unsafe { *(&raw const n as *const fn() -> u8) }\n\
             }\n",
            "returns a function pointer",
        ),
    ] {
        let bad = Capture::new(bad_src.as_bytes());
        let bad_out = bad.selected_command().output().unwrap();
        assert_eq!(bad_out.status.code(), Some(1), "{name}: {bad_out:?}");
        let fail = status(&bad_out);
        assert_eq!(fail["status"], "unsupported", "{name}: {fail}");
        assert!(
            fail.to_string().to_lowercase().contains(&needle.to_lowercase()),
            "{name}: expected {needle:?} in {fail}"
        );
        bad.assert_no_capture_artifacts();
    }
}

/// The lifetimes that a function pointer promises are those of its function. A
/// `W<'a, 'b>` is only for a `'b` that outlives `'a`, and `longer` takes that
/// for granted. In the first refused case, no `unsafe` is needed to call it
/// without (rust-lang/rust#25860). In those with `hidden`, only an associated
/// type implies the bound, so no type of a value of that function shows it. A
/// pointer to `forever` or `both` can have a shorter lifetime in place of
/// `'static` or `'a`, and MIR has erased these. See also
/// `profile_v2_refuses_callables_with_hidden_bounds`.
#[test]
fn profile_v2_refuses_fn_pointers_with_other_lifetimes() {
    const FUNCTIONS: &str = "\
        use core::{marker::PhantomData, mem::transmute, ops::Deref};\n\
        pub struct W<'a, 'b: 'a>(PhantomData<&'a ()>, PhantomData<&'b ()>);\n\
        fn longer<'a, 'b>(_: W<'a, 'b>, x: &'b mut u8, _: &()) -> &'a mut u8 { x }\n\
        fn hidden<'a, 'b>(x: (<&'a &'b u8 as Deref>::Target, &'a u8, &'b mut u8)) -> &'a mut u8 {\n\
            x.2\n\
        }\n\
        fn apply<'b, F>(f: F, x: &'b mut u8) -> &'static mut u8\n\
        where\n\
            F: Fn((&'b u8, &'static u8, &'b mut u8)) -> &'static mut u8,\n\
        {\n\
            f((&0, &0, x))\n\
        }\n\
        pub trait Of<X> { type Out; }\n\
        impl<X> Of<X> for () { type Out = u8; }\n\
        fn hidden_by<'a, 'b, T: for<'x, 'y> Of<&'x &'y u8>>(\n\
            x: (<T as Of<&'a &'b u8>>::Out, &'a u8, &'b mut u8),\n\
        ) -> &'a mut u8 {\n\
            x.2\n\
        }\n\
        pub struct Contra<'a, T: 'a>(PhantomData<fn(&'a ())>, PhantomData<T>);\n\
        fn forever<'b>(_: Contra<'static, &'b ()>, x: &'b mut u8) -> &'static mut u8 { x }\n\
        pub trait In<'c> { type Out; }\n\
        impl<'c> In<'c> for () { type Out = (); }\n\
        fn both<'a: 'a, 'b: 'b, 'c>(\n\
            _: Contra<'a, (&'b (), <() as In<'c>>::Out)>, x: &'b mut u8, _: &u8,\n\
        ) -> &'a mut u8 {\n\
            x\n\
        }\n\
        fn other(x: &&u8, _: &'static u8) -> &'static u8 { &7 }\n\
        fn byte(x: <[u8; 2] as IntoIterator>::Item) -> u8 { x }\n\
        fn inner<'a>(x: &'a &u8) -> &'a u8 { x }\n\
        fn same<T>(x: &T) -> &T { x }\n\
        fn item<I: Iterator>(_: &I::Item) -> u8 { 7 }\n\
        fn count(x: &[u8]) -> usize { x.len() }\n\
        fn keep(x: &'static u8) -> &'static u8 { x }\n\
        pub struct S<'a>(&'a u8);\n\
        impl<'a> S<'a> {\n\
            fn read(&self) -> u8 { *self.0 }\n\
            fn into(self) -> &'a u8 { self.0 }\n\
        }\n\
        pub struct Callback<'a> { f: fn(&'a u8) -> u8 }\n\
        pub struct Plain { f: fn(&u8) -> u8 }\n";
    let capture = |body: &str| {
        let capture = Capture::new(format!("{FUNCTIONS}{body}").as_bytes());
        let output = capture.selected_command().output().unwrap();
        (capture, output)
    };
    for body in [
        // No bound, one of the function for a type without lifetimes, or one
        // that the type of the pointer has too.
        "pub fn selected(x: &[u8]) -> usize { let f: fn(&[u8]) -> usize = count; f(x) }",
        "pub fn selected(x: &u8) -> u8 { let f: fn(&u8) -> &u8 = same; *f(x) }",
        "pub fn selected() -> u8 { let f: fn(&u32) -> u8 = item::<core::ops::Range<u32>>; f(&1) }",
        "pub fn selected(x: &u8) -> u8 { let f: for<'a> fn(&'a &u8) -> &'a u8 = inner; *f(&x) }",
        "pub fn selected(x: &u8) -> u8 { let f: fn(&&u8, &'static u8) -> &'static u8 = other; *f(&x, &1) }",
        // A call by name proves each bound. An associated type may also imply
        // none, or one that another type shows.
        "pub fn selected(x: &'static mut u8) -> u8 { *hidden((&0, &0, x)) }",
        "pub fn selected(x: Option<u8>) -> Option<u8> { x.map(byte) }",
        "fn shown<'a, 'b>(x: &'a &'b u8) -> <&'a &'b u8 as Deref>::Target { x }
         pub fn selected(x: &u8) -> u8 { *Some(&x).map(shown).unwrap() }",
        // A lifetime of the `impl`, which is the same in each call.
        "pub fn selected<'a>(x: &'a u8) -> u8 { let f: fn(S<'a>) -> &'a u8 = S::into; *f(S(x)) }",
        "const F: fn(&u8) -> &u8 = same; pub fn selected(x: u8) -> u8 { *F(&x) }",
        "const F: for<'a> fn(&'a &u8) -> &'a u8 = inner; pub fn selected(x: &u8) -> u8 { *F(&x) }",
        "const F: fn(&'static u8) -> &'static u8 = keep; pub fn selected() -> u8 { *F(&4) }",
        "pub fn selected(x: &Plain) -> &'static Plain { unsafe { transmute(x) } }",
    ] {
        let (_capture, output) = capture(body);
        assert_eq!(output.status.code(), Some(0), "{body}: {output:?}");
    }
    let (lost, constant, transmuted) =
        ("one lifetime is as long as another", "another signature", "can then promise lifetimes");
    let value = "a call through a value does not check that";
    for (body, needle) in [
        (
            "pub fn selected(x: &mut u8) -> &'static mut u8 {
                 let f: for<'a, 'b> fn((&'b u8, &'a u8, &'b mut u8)) -> &'a mut u8 = hidden;
                 f((&0, &0, x))
             }",
            lost,
        ),
        (
            "const F: for<'a, 'b> fn((&'b u8, &'a u8, &'b mut u8)) -> &'a mut u8 = hidden;
             pub fn selected(x: &mut u8) -> &'static mut u8 { F((&0, &0, x)) }",
            lost,
        ),
        ("pub fn selected(x: &mut u8) -> &'static mut u8 { apply(hidden, x) }", value),
        (
            "pub fn selected(x: &mut u8) -> Option<&'static mut u8> {
                 Some((&0, &0, x)).map(hidden)
             }",
            value,
        ),
        (
            "pub fn selected(x: &mut u8) -> Option<&'static mut u8> {
                 Some((0, &0, x)).map(hidden_by::<()>)
             }",
            value,
        ),
        (
            "pub fn selected(x: &mut u8) -> &'static mut u8 {
                 let f: fn(W<'static, 'static>, &mut u8, &()) -> &'static mut u8 = longer;
                 f(W(PhantomData, PhantomData), x, &())
             }",
            lost,
        ),
        (
            "pub fn selected(x: &'static u8) -> u8 {
                 let f: for<'a> fn(&'a &'static u8) -> &'a u8 = inner;
                 *f(&x)
             }",
            lost,
        ),
        (
            "pub fn selected<'a>(x: &'a u8) -> u8 {
                 let f: for<'b> fn(&'b &'a u8) -> &'b &'a u8 = same::<&'a u8>;
                 **f(&x)
             }",
            lost,
        ),
        (
            "pub fn selected<'a>(x: &'a u8) -> u8 {
                 let f: fn(&&'a u8) -> u8 = item::<core::slice::Iter<'a, u8>>;
                 f(&x)
             }",
            lost,
        ),
        (
            "pub fn selected<'a>(x: &'a u8) -> u8 {
                 let f: for<'b> fn(&'b S<'a>) -> u8 = S::read;
                 f(&S(x))
             }",
            lost,
        ),
        (
            "pub fn selected<'a>(x: &'a mut u8) -> &'static mut u8 {
                 let f: for<'b> fn(Contra<'a, &'b ()>, &'b mut u8) -> &'static mut u8 = forever;
                 f(Contra(PhantomData, PhantomData), x)
             }",
            lost,
        ),
        (
            "const F: for<'b> fn(Contra<'static, &'b ()>, &'b mut u8) -> &'static mut u8 = forever;
             pub fn selected<'a>(x: &'a mut u8) -> &'static mut u8 {
                 let f: for<'b> fn(Contra<'a, &'b ()>, &'b mut u8) -> &'static mut u8 = F;
                 f(Contra(PhantomData, PhantomData), x)
             }",
            lost,
        ),
        (
            "pub fn selected<'a>(x: &'a mut u8) -> &'static mut u8 {
                 let f: fn(Contra<'a, (&'a (), ())>, &'a mut u8, &u8) -> &'static mut u8 = both;
                 f(Contra(PhantomData, PhantomData), x, &0)
             }",
            lost,
        ),
        (
            "const F: fn(&u8) -> &'static u8 = unsafe { transmute(same as fn(&u8) -> &u8) };
             pub fn selected(x: u8) -> u8 { *F(&x) }",
            constant,
        ),
        (
            "const F: fn(&'static u8) -> &'static u8 = same;
             pub fn selected() -> u8 { *F(&1) }",
            constant,
        ),
        (
            "impl<'a> S<'a> {
                 const F: fn(&'a u8) -> &'static u8 =
                     unsafe { transmute(keep as fn(&'static u8) -> &'static u8) };
             }
             pub fn selected(x: &u8) -> u8 { *S::F(x) }",
            constant,
        ),
        (
            "pub fn selected<'a>(f: fn(&'a u8) -> &'a u8) -> fn(&'a u8) -> &'static u8 {
                 unsafe { transmute(f) }
             }",
            transmuted,
        ),
        (
            "pub fn selected<'a>(x: Callback<'a>) -> Callback<'static> { unsafe { transmute(x) } }",
            transmuted,
        ),
        (
            "pub fn selected<'a>(x: &[Callback<'a>; 1]) -> &'static [Callback<'static>; 1] {
                 unsafe { transmute(x) }
             }",
            transmuted,
        ),
    ] {
        let (capture, output) = capture(body);
        assert_eq!(output.status.code(), Some(1), "{body}: {output:?}");
        let report = status(&output);
        assert_eq!(report["status"], "unsupported", "{body}: {report}");
        assert!(report.to_string().contains(needle), "{body}: expected {needle:?} in {report}");
        capture.assert_no_capture_artifacts();
    }
    // A constant that no captured function reads can still be called from
    // another crate.
    for (body, needle) in [
        ("pub const F: for<'a> fn(&'a &u8) -> &'a u8 = inner;", None),
        ("pub const F: for<'a> fn(&'a &'static u8) -> &'a u8 = inner;", Some(constant)),
        (
            "pub const F: for<'a, 'b> fn((&'b u8, &'a u8, &'b mut u8)) -> &'a mut u8 = hidden;",
            Some(lost),
        ),
    ] {
        let capture = Capture::new(format!("{FUNCTIONS}{body}").as_bytes());
        let output = capture.command().arg("--scope=crate").output().unwrap();
        let report = status(&output).to_string();
        match needle {
            None => assert_eq!(output.status.code(), Some(0), "{body}: {output:?}"),
            Some(needle) => assert!(report.contains(needle), "{body}: {report}"),
        }
    }
}

/// A function or closure is a value only if a call through it proves each bound
/// between lifetimes that it takes for granted. `rustc` accepts each refused
/// case, which makes a reference live longer without `unsafe`.
#[test]
fn profile_v2_refuses_callables_with_hidden_bounds() {
    // `go` knows the result of `f` only as an associated type.
    const FUNCTIONS: &str = "\
        use core::{marker::PhantomData, ops::Deref};\n\
        pub trait Call<T> { type Out; fn call(self, t: T) -> Self::Out; }\n\
        impl<T, U, F: FnOnce(T) -> U> Call<T> for F {\n\
            type Out = U;\n\
            fn call(self, t: T) -> U { self(t) }\n\
        }\n\
        pub trait First { type X; fn first(self) -> Self::X; }\n\
        impl<A, B> First for (A, B) { type X = A; fn first(self) -> A { self.0 } }\n\
        fn go<T, F: Call<T>>(f: F, t: T) -> <F::Out as First>::X where F::Out: First {\n\
            f.call(t).first()\n\
        }\n\
        pub struct W<'a, 'b: 'a>(PhantomData<&'a ()>, PhantomData<&'b ()>);\n\
        pub trait Keep<T> { type Out; fn keep(self, t: T) -> Self::Out; }\n\
        impl<'a, 'b> Keep<&'b mut u8> for W<'a, 'b> {\n\
            type Out = &'a mut u8;\n\
            fn keep(self, t: &'b mut u8) -> &'a mut u8 { t }\n\
        }\n\
        fn keep<T, F: Call<()>>(f: F, t: T) -> <F::Out as Keep<T>>::Out\n\
        where\n\
            F::Out: Keep<T>,\n\
        {\n\
            f.call(()).keep(t)\n\
        }\n\
        fn marked<F>(f: F) -> F\n\
        where\n\
            F: for<'b> Fn(&'b mut u8) -> (&'static mut u8, PhantomData<&'static &'b ()>),\n\
        {\n\
            f\n\
        }\n";
    let capture = |body: &str| {
        let capture = Capture::new(format!("{FUNCTIONS}{body}").as_bytes());
        let output = capture.selected_command().output().unwrap();
        (capture, output)
    };
    for body in [
        "pub fn selected(x: &mut u8) -> &mut u8 { go(|x| (x, 7u8), x) }",
        "pub fn selected(x: &mut u8) -> Option<&mut u8> { Some(x).map(|x| x) }",
        // An argument or a where-clause shows the bound of the result.
        "type Of<'a, 'b> = PhantomData<&'a &'b ()>;
         fn shown<'a, 'b>(x: (Of<'a, 'b>, &'b mut u8)) -> (&'a mut u8, Of<'a, 'b>) { (x.1, x.0) }
         pub fn selected<'a>(x: &'a mut u8) -> &'a mut u8 { go(shown, (PhantomData, x)) }",
        "fn shown<'a, 'b: 'a>(x: &'b mut u8) -> (&'a mut u8, PhantomData<&'a &'b ()>) {
             (x, PhantomData)
         }
         pub fn selected<'a>(x: &'a mut u8) -> &'a mut u8 { go(shown, x) }",
        // The result of the closure implies `V: 'static`. So does `Tree<V>`,
        // the type of the impl around the closure.
        "struct Guard<'a, V: 'static>(u8, PhantomData<(&'a (), V)>);
         struct Tree<V: 'static>(PhantomData<V>);
         impl<V> Tree<V> {
             fn get(&self, x: Option<u8>) -> Option<Guard<'static, V>> {
                 x.map(|x| Guard(x, PhantomData))
             }
         }
         pub fn selected(x: Option<u8>) -> u8 {
             Tree::<&u8>(PhantomData).get(x).map_or(0, |x| x.0)
         }",
    ] {
        let (_capture, output) = capture(body);
        assert_eq!(output.status.code(), Some(0), "{body}: {output:?}");
    }
    let value = "a call through a value does not check that";
    let closure = "a call does not check that";
    for (body, needle) in [
        // Lifetimes that the caller gives the function where it names it.
        (
            "fn longer<'a: 'a, 'b: 'b>(
                 x: (<&'a &'b u8 as Deref>::Target, &'b mut u8),
             ) -> &'a mut u8 {
                 x.1
             }
             pub fn selected(x: &mut u8) -> Option<&'static mut u8> { Some((&0, x)).map(longer) }",
            value,
        ),
        (
            "pub struct P<'a, 'b>(&'a (), &'b ());
             impl<'a, 'b> P<'a, 'b> {
                 fn longer(x: (<&'a &'b u8 as Deref>::Target, &'b mut u8)) -> &'a mut u8 { x.1 }
             }
             pub fn selected(x: &mut u8) -> Option<&'static mut u8> {
                 Some((&0, x)).map(P::longer)
             }",
            value,
        ),
        // Only the result implies the bound.
        (
            "fn longer<'b>(x: &'b mut u8) -> (&'static mut u8, PhantomData<&'static &'b ()>) {
                 (x, PhantomData)
             }
             pub fn selected(x: &mut u8) -> &'static mut u8 { go(longer, x) }",
            value,
        ),
        (
            "pub fn selected(x: &mut u8) -> &'static mut u8 { go(marked(|x| (x, PhantomData)), x) }",
            closure,
        ),
        // The lifetimes are those of the function around the closure.
        (
            "pub fn selected(x: &mut u8) -> &'static mut u8 {
                 keep(|()| W(PhantomData, PhantomData), x)
             }",
            closure,
        ),
        // The function around the closure seems to take `V: 'static` for
        // granted, but the borrow checker does not take it from these types: an
        // associated type in the header of the impl,
        (
            "pub struct Guard<V: 'static>(PhantomData<V>);
             pub trait Stat { fn stat(self) -> &'static mut u8 where Self: 'static; }
             impl<'a> Stat for &'a mut u8 {
                 fn stat(self) -> &'static mut u8 where Self: 'static { self }
             }
             pub trait Id { type X; }
             impl<V> Id for Guard<V> { type X = u8; }
             pub trait Ext<V> { fn ext(v: V) -> &'static mut u8; }
             impl<V: Stat> Ext<V> for <Guard<V> as Id>::X {
                 fn ext(v: V) -> &'static mut u8 {
                     go(|v: V| (v.stat(), Guard(PhantomData::<V>)), v)
                 }
             }
             pub fn selected(x: &mut u8) -> &'static mut u8 { <u8 as Ext<_>>::ext(x) }",
            closure,
        ),
        // an associated type that only normalizes for the type arguments of
        // one caller,
        (
            "pub struct Guard<V: 'static>(PhantomData<V>);
             pub trait Stat { fn stat(self) -> &'static mut u8 where Self: 'static; }
             impl<'a> Stat for &'a mut u8 {
                 fn stat(self) -> &'static mut u8 where Self: 'static { self }
             }
             pub struct C;
             pub trait Out<'z> { type O; }
             pub trait Mk { type Q; }
             impl<X: ?Sized + for<'z> Out<'z>> Mk for X { type Q = <X as Out<'static>>::O; }
             pub trait Top { type P<V>: ?Sized + Mk; }
             impl Top for C { type P<V> = dyn for<'z> Out<'z, O = Guard<(&'z (), V)>>; }
             fn root<T: Top, V: Stat>(
                 v: V,
                 _: PhantomData<<T::P<V> as Mk>::Q>,
             ) -> &'static mut u8 {
                 go(|v: V| (v.stat(), Guard(PhantomData::<V>)), v)
             }
             fn mid<T: Top, V: Stat>(v: V) -> &'static mut u8 { root::<T, V>(v, PhantomData) }
             pub fn selected(x: &mut u8) -> &'static mut u8 { mid::<C, _>(x) }",
            closure,
        ),
        // and an opaque type.
        (
            "pub struct Guard<V: 'static>(PhantomData<V>);
             pub trait Stat { fn stat(self) -> &'static mut u8 where Self: 'static; }
             impl<'a> Stat for &'a mut u8 {
                 fn stat(self) -> &'static mut u8 where Self: 'static { self }
             }
             pub struct C;
             pub trait Out<'z> { type O; }
             pub trait Mk { type Q; }
             impl<X: ?Sized + for<'z> Out<'z>> Mk for X { type Q = <X as Out<'static>>::O; }
             pub trait Top { type P<V>: ?Sized + Mk; }
             impl Top for C { type P<V> = dyn for<'z> Out<'z, O = Guard<(&'z (), V)>>; }
             fn ghost<T: Top, V>() -> impl Sized { PhantomData::<<T::P<V> as Mk>::Q> }
             fn root<V: Stat>(v: V) -> (&'static mut u8, impl Sized) {
                 (go(|v: V| (v.stat(), Guard(PhantomData::<V>)), v), ghost::<C, V>())
             }
             pub fn selected(x: &mut u8) -> &'static mut u8 { root(x).0 }",
            closure,
        ),
    ] {
        let (capture, output) = capture(body);
        assert_eq!(output.status.code(), Some(1), "{body}: {output:?}");
        let report = status(&output);
        assert_eq!(report["status"], "unsupported", "{body}: {report}");
        assert!(report.to_string().contains(needle), "{body}: expected {needle:?} in {report}");
        capture.assert_no_capture_artifacts();
    }
}

/// Profile v2 captures crate-local Rust-ABI function-pointer reification
/// (`ReifyFnPointer`), `UnsafeFnPointer` widening, pure `const F: fn(...) = f;`
/// constants (`ConstLit::FnPtr`), generic and local trait-impl reification, and
/// indirect `CallIndirect` terminators, while refusing non-Rust ABIs,
/// `#[track_caller]`, `ClosureFnPointer`, external-function reification, and
/// foreign-function reification fail-closed.
#[test]
fn profile_v2_captures_reified_and_indirect_fn_ptr_calls() {
    let source = b"
fn inc(x: u32) -> u32 { x.wrapping_add(1) }
fn dbl(x: u32) -> u32 { x.wrapping_mul(2) }
fn id<T>(x: T) -> T { x }

pub trait Op {
    fn step(x: u32) -> u32;
}
pub struct PlusTwo;
impl Op for PlusTwo {
    fn step(x: u32) -> u32 { x.wrapping_add(2) }
}

pub const CONST_INC: fn(u32) -> u32 = inc;

pub struct Wrapper {
    pub f: fn(u32) -> u32,
}

fn apply(f: fn(u32) -> u32, x: u32) -> u32 {
    f(x)
}

pub fn selected(flag: bool, x: u32) -> u32 {
    let f: fn(u32) -> u32 = if flag { inc } else { dbl };
    let w = Wrapper { f };
    let a = (w.f)(x);
    let g: fn(u32) -> u32 = id::<u32>;
    let h: fn(u32) -> u32 = PlusTwo::step;
    let uf: unsafe fn(u32) -> u32 = f;
    let b = unsafe { uf(a) };
    let c = apply(g, b);
    let d = CONST_INC(c);
    h(d)
}
";
    let fixture = Capture::new(source);
    let out = fixture.selected_command().output().unwrap();
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    assert_eq!(status(&out)["status"], "captured");
    let lean = fixture.lean_source();
    assert!(lean.contains("Trusted.MirAst.Rvalue.reifyFnPtr"), "{lean}");
    assert!(lean.contains("Trusted.MirAst.CastKind.unsafeFnPointer"), "{lean}");
    assert!(lean.contains("Trusted.MirAst.ConstLit.fnPtr"), "{lean}");
    assert!(lean.contains("Trusted.MirAst.TerminatorKind.callIndirect"), "{lean}");

    // Diverging indirect call (`fn() -> !`) lowers cleanly to `Unsupported`
    // (same conservative diverging-call rule as direct diverging calls).
    let div_fix = Capture::new(b"pub fn selected(f: fn() -> !) -> ! { f() }\n");
    let div_out = div_fix.selected_command().output().unwrap();
    assert_eq!(div_out.status.code(), Some(0), "{div_out:?}");
    assert!(div_fix.lean_source().contains("Trusted.MirAst.TerminatorKind.unsupported"));

    for (name, bad_src, needle) in [
        (
            "c_unwind_abi_indirect_call",
            "pub fn selected(f: extern \"C-unwind\" fn(u32) -> u32, x: u32) -> u32 { f(x) }\n",
            "fn-pointer ABI",
        ),
        (
            "system_unwind_abi_indirect_call",
            "pub fn selected(f: extern \"system-unwind\" fn(u32) -> u32, x: u32) -> u32 { f(x) }\n",
            "fn-pointer ABI",
        ),
        (
            "c_variadic_indirect_call",
            "pub unsafe fn selected(f: unsafe extern \"C\" fn(u32, ...) -> u32, x: u32) -> u32 { unsafe { f(x) } }\n",
            "C-variadic function pointers are unsupported",
        ),
        (
            "exotic_sysv64_indirect_call",
            "pub fn selected(f: extern \"sysv64\" fn(u32) -> u32, x: u32) -> u32 { f(x) }\n",
            "fn-pointer ABI",
        ),
        (
            "exotic_win64_indirect_call",
            "pub fn selected(f: extern \"win64\" fn(u32) -> u32, x: u32) -> u32 { f(x) }\n",
            "fn-pointer ABI",
        ),
        (
            "reify_extern_c_fn_without_opt_in",
            "extern \"C\" fn cf(x: u32) -> u32 { x }\n\
             pub fn selected() -> extern \"C\" fn(u32) -> u32 { cf as extern \"C\" fn(u32) -> u32 }\n",
            "only non-variadic Rust ABI functions are admitted",
        ),
        (
            "reify_c_unwind_fn",
            "extern \"C-unwind\" fn cu(x: u32) -> u32 { x }\n\
             pub fn selected() -> extern \"C-unwind\" fn(u32) -> u32 { cu }\n",
            "fn-pointer ABI",
        ),
        (
            "reify_sysv64_fn",
            "extern \"sysv64\" fn sv(x: u32) -> u32 { x }\n\
             pub fn selected() -> extern \"sysv64\" fn(u32) -> u32 { sv }\n",
            "fn-pointer ABI",
        ),
        (
            "unsafe_coercion_c_unwind",
            "pub fn selected(f: extern \"C-unwind\" fn(u32) -> u32) -> unsafe extern \"C-unwind\" fn(u32) -> u32 { f }\n",
            "unsupported UnsafeFnPointer coercion",
        ),
        (
            "reify_foreign_fn",
            "unsafe extern \"C\" { fn c_ext(x: u32) -> u32; }\n\
             pub fn selected() -> unsafe extern \"C\" fn(u32) -> u32 { c_ext }\n",
            "reifying foreign function",
        ),
        (
            "reify_track_caller_fn",
            "#[track_caller] fn tc(x: u32) -> u32 { x }\n\
             pub fn selected() -> fn(u32) -> u32 { tc }\n",
            "#[track_caller]",
        ),
        (
            "reify_external_core_fn",
            "pub fn selected() -> fn(u32) { core::mem::drop::<u32> }\n",
            "reifying external function",
        ),
        (
            "closure_fn_pointer_coercion",
            "pub fn selected() -> fn(u32) -> u32 { let c = |x: u32| x; c as fn(u32) -> u32 }\n",
            "closure value escapes",
        ),
        (
            "const_fn_ptr_external",
            "pub const EXT: fn(u32) = core::mem::drop::<u32>;\n\
             pub fn selected() -> fn(u32) { EXT }\n",
            "unsupported",
        ),
    ] {
        let bad = Capture::new(bad_src.as_bytes());
        let bad_out = bad.selected_command().output().unwrap();
        assert_eq!(bad_out.status.code(), Some(1), "{name}: {bad_out:?}");
        let fail = status(&bad_out);
        assert_eq!(fail["status"], "unsupported", "{name}: {fail}");
        assert!(
            fail.to_string().to_lowercase().contains(&needle.to_lowercase()),
            "{name}: expected {needle:?} in {fail}"
        );
        bad.assert_no_capture_artifacts();
    }
}

/// Wave-3B Lane `T2-22a`: non-variadic non-unwinding `extern "C"` and Linux
/// `extern "system"` FFI call boundaries across direct intra-crate calls,
/// function-pointer reification, `UnsafeFnPointer` widening, pure `const`
/// function pointers, indirect `CallIndirect` terminators (with pinned
/// `AbiKind`), and `--assume-stub` foreign declarations, while keeping
/// `C-unwind` / `system-unwind`, `c_variadic`, exotic ABIs, and non-Rust
/// `unsafe trait` / `unsafe impl` fail-closed.
#[test]
fn profile_v2_captures_ffi_c_and_system_direct_and_indirect_calls() {
    // 1. Calling an `extern "C"` or `extern "system"` fn-pointer parameter from
    //    a Rust-ABI function succeeds even WITHOUT `--allow-foreign-exports`
    //    (the body itself is Rust ABI; no `ffi_exports.json` is emitted) and
    //    pins the call-site `AbiKind` on `TerminatorKind.callIndirect`.
    let param_only = Capture::new(
        b"pub fn selected(\n\
              fc: extern \"C\" fn(u32) -> u32,\n\
              fs: extern \"system\" fn(u32) -> u32,\n\
              x: u32,\n\
          ) -> u32 {\n\
              let ufc: unsafe extern \"C\" fn(u32) -> u32 = fc;\n\
              let ufs: unsafe extern \"system\" fn(u32) -> u32 = fs;\n\
              unsafe { ufs(ufc(x)) }\n\
          }\n",
    );
    let param_out = param_only.selected_command().output().unwrap();
    assert_eq!(param_out.status.code(), Some(0), "{param_out:?}");
    let param_lean = param_only.lean_source();
    assert!(
        param_lean.contains("Trusted.MirAst.TerminatorKind.callIndirect\n"),
        "{param_lean}"
    );
    assert!(param_lean.contains("(Trusted.MirAst.CallAbi.c false)"), "{param_lean}");
    assert!(param_lean.contains("(Trusted.MirAst.CallAbi.system false)"), "{param_lean}");
    assert!(param_lean.contains("Trusted.MirAst.CastKind.unsafeFnPointer"), "{param_lean}");
    assert!(!param_only.output.join("ffi_exports.json").exists());

    // 2. With `--allow-foreign-exports`, monomorphic crate-local `extern "C"`
    //    and `extern "system"` definitions capture in whole-crate scope across
    //    direct calls, safe trait methods, struct/ref params, reification,
    //    `UnsafeFnPointer` widening, pure `const` fn pointers, and indirect
    //    calls; generic `extern "C"` callees capture via monomorphization in
    //    selected scope.
    let full_src = b"
#[repr(C)]
#[derive(Copy, Clone)]
pub struct Pair {
    pub a: u32,
    pub b: u32,
}

extern \"C\" fn c_inc(x: u32) -> u32 { x.wrapping_add(1) }
extern \"system\" fn sys_dbl(x: u32) -> u32 { x.wrapping_mul(2) }
unsafe extern \"C\" fn c_add_pair(p: Pair, r: &u32, out: &mut u32) -> u32 {
    *out = p.a.wrapping_add(p.b);
    out.wrapping_add(*r)
}

pub trait ForeignOp {
    extern \"C\" fn apply(x: u32) -> u32;
}
pub struct PlusFive;
impl ForeignOp for PlusFive {
    extern \"C\" fn apply(x: u32) -> u32 { x.wrapping_add(5) }
}

pub const CONST_C: extern \"C\" fn(u32) -> u32 = c_inc;
pub const CONST_SYS: extern \"system\" fn(u32) -> u32 = sys_dbl;

pub fn selected(flag: bool, x: u32) -> u32 {
    let direct = c_inc(sys_dbl(x));
    let mut slot = 0u32;
    let p_sum = unsafe { c_add_pair(Pair { a: direct, b: 3 }, &x, &mut slot) };
    let tr_v = PlusFive::apply(p_sum);
    let fc: extern \"C\" fn(u32) -> u32 = if flag { c_inc } else { PlusFive::apply };
    let fs: extern \"system\" fn(u32) -> u32 = sys_dbl;
    let ufc: unsafe extern \"C\" fn(u32) -> u32 = fc;
    let ufs: unsafe extern \"system\" fn(u32) -> u32 = fs;
    let a = unsafe { ufc(tr_v) };
    let b = unsafe { ufs(a) };
    CONST_SYS(CONST_C(b))
}
";
    let full = Capture::new(full_src);
    let mut cmd = full.command();
    cmd.arg("--scope=crate").arg("--allow-foreign-exports");
    let full_out = cmd.output().unwrap();
    assert_eq!(full_out.status.code(), Some(0), "{full_out:?}");
    let full_status = status(&full_out);
    assert_eq!(full_status["status"], "captured", "{full_status}");
    let full_lean = full.lean_source();
    assert!(full_lean.contains("abi := (Trusted.MirAst.AbiKind.c false)"), "{full_lean}");
    assert!(full_lean.contains("abi := (Trusted.MirAst.AbiKind.system false)"), "{full_lean}");
    assert!(full_lean.contains("Trusted.MirAst.Rvalue.reifyFnPtr"), "{full_lean}");
    assert!(full_lean.contains("Trusted.MirAst.ConstLit.fnPtr"), "{full_lean}");
    assert!(full_lean.contains("Trusted.MirAst.TerminatorKind.callIndirect"), "{full_lean}");
    assert!(full.output.join("ffi_exports.json").exists());

    // 2b. Generic `extern "C"` callee monomorphized under selected scope.
    let gen_src = b"
extern \"C\" fn c_id<T>(x: T) -> T { x }
pub fn selected(x: u32) -> u32 { c_id::<u32>(x) }
";
    let gen_fix = Capture::new(gen_src);
    let mut gen_cmd = gen_fix.selected_command();
    gen_cmd.arg("--allow-foreign-exports");
    let gen_out = gen_cmd.output().unwrap();
    assert_eq!(gen_out.status.code(), Some(0), "{gen_out:?}");
    let gen_lean = gen_fix.lean_source();
    assert!(gen_lean.contains("abi := (Trusted.MirAst.AbiKind.c false)"), "{gen_lean}");

    // 3. External `--assume-stub` `extern "C"` and `extern "system"` foreign
    //    declarations remain admitted alongside Rust callers.
    let stub_src = b"
unsafe extern \"C\" {
    pub fn ext_c(x: u32) -> u32;
}
unsafe extern \"system\" {
    pub fn ext_sys(x: u32) -> u32;
}
pub fn selected(x: u32) -> u32 {
    unsafe { ext_sys(ext_c(x)) }
}
";
    let stub_fix = Capture::new(stub_src);
    let mut stub_cmd = stub_fix.command();
    stub_cmd
        .arg("--scope=crate")
        .arg("--assume-stub=ext_c")
        .arg("--assume-stub=ext_sys");
    let stub_out = stub_cmd.output().unwrap();
    assert_eq!(stub_out.status.code(), Some(0), "{stub_out:?}");
    let stub_lean = stub_fix.lean_source();
    assert!(stub_lean.contains("isExternal := true"), "{stub_lean}");
    assert!(stub_lean.contains("abi := (Trusted.MirAst.AbiKind.c false)"), "{stub_lean}");
    assert!(stub_lean.contains("abi := (Trusted.MirAst.AbiKind.system false)"), "{stub_lean}");

    // 4. Even WITH `--allow-foreign-exports`, `C-unwind`, `system-unwind`,
    //    `c_variadic`, exotic ABIs, and non-Rust `unsafe trait` / `unsafe impl`
    //    remain strictly fail-closed.
    for (name, bad_src, needle) in [
        (
            "c_unwind_direct_with_opt_in",
            "pub extern \"C-unwind\" fn bad(x: u32) -> u32 { x }\n",
            "only non-variadic Rust and non-unwinding",
        ),
        (
            "system_unwind_direct_with_opt_in",
            "pub extern \"system-unwind\" fn bad(x: u32) -> u32 { x }\n",
            "only non-variadic Rust and non-unwinding",
        ),
        (
            "exotic_sysv64_direct_with_opt_in",
            "pub extern \"sysv64\" fn bad(x: u32) -> u32 { x }\n",
            "only non-variadic Rust and non-unwinding",
        ),
        (
            "c_unwind_const_fnptr_with_opt_in",
            "pub const BAD: extern \"C-unwind\" fn(u32) -> u32 = { extern \"C-unwind\" fn f(x: u32) -> u32 { x } f };\n\
             pub fn ok() -> u32 { 0 }\n",
            "unsupported",
        ),
        (
            "unsafe_trait_extern_c_with_opt_in",
            "pub unsafe trait BadFfiTrait { extern \"C\" fn f(x: u32) -> u32; }\n\
             pub fn ok() -> u32 { 0 }\n",
            "unsafe trait",
        ),
    ] {
        let bad = Capture::new(bad_src.as_bytes());
        let mut bad_cmd = bad.command();
        bad_cmd.arg("--scope=crate").arg("--allow-foreign-exports");
        let bad_out = bad_cmd.output().unwrap();
        assert_eq!(bad_out.status.code(), Some(1), "{name}: {bad_out:?}");
        let fail = status(&bad_out);
        assert_eq!(fail["status"], "unsupported", "{name}: {fail}");
        assert!(
            fail.to_string().to_lowercase().contains(&needle.to_lowercase()),
            "{name}: expected {needle:?} in {fail}"
        );
        bad.assert_no_capture_artifacts();
    }
}

#[test]
fn cell_ref_and_ref_mut_map_split_capture_and_fail_closed() {
    // Verbatim `zerocopy` `SplitByteSlice` pattern on `core::cell::Ref` and
    // `core::cell::RefMut`, plus `Ref<'_, str>`, `Fn` move-closure adapter, and
    // crate-local `FnDef` callback — all under `--experimental-tree-borrows`
    // and `--panic=abort`.
    let src = br#"
use core::cell::{Ref, RefMut};

pub unsafe trait SplitByteSlice: Sized {
    unsafe fn split_at_unchecked(self, mid: usize) -> (Self, Self);
}

unsafe impl SplitByteSlice for &[u8] {
    unsafe fn split_at_unchecked(self, mid: usize) -> (Self, Self) {
        let ptr = self.as_ptr();
        let len = self.len();
        unsafe {
            (
                core::slice::from_raw_parts(ptr, mid),
                core::slice::from_raw_parts(ptr.add(mid), len - mid),
            )
        }
    }
}

unsafe impl SplitByteSlice for &mut [u8] {
    unsafe fn split_at_unchecked(self, mid: usize) -> (Self, Self) {
        let ptr = self.as_mut_ptr();
        let len = self.len();
        unsafe {
            (
                core::slice::from_raw_parts_mut(ptr, mid),
                core::slice::from_raw_parts_mut(ptr.add(mid), len - mid),
            )
        }
    }
}

unsafe impl SplitByteSlice for Ref<'_, [u8]> {
    unsafe fn split_at_unchecked(self, mid: usize) -> (Self, Self) {
        Ref::map_split(self, |slice| unsafe { SplitByteSlice::split_at_unchecked(slice, mid) })
    }
}

unsafe impl SplitByteSlice for RefMut<'_, [u8]> {
    unsafe fn split_at_unchecked(self, mid: usize) -> (Self, Self) {
        RefMut::map_split(self, |slice| unsafe { SplitByteSlice::split_at_unchecked(slice, mid) })
    }
}

pub fn split_str<'a>(r: Ref<'a, str>) -> (Ref<'a, str>, Ref<'a, str>) {
    Ref::map_split(r, |s| (s, s))
}

fn split_via_fn<'a, F: Fn(&[u8]) -> (&[u8], &[u8])>(
    r: Ref<'a, [u8]>,
    f: F,
) -> (Ref<'a, [u8]>, Ref<'a, [u8]>) {
    Ref::map_split(r, f)
}

pub fn split_fn_move_closure<'a>(r: Ref<'a, [u8]>, mid: usize) -> (Ref<'a, [u8]>, Ref<'a, [u8]>) {
    split_via_fn(r, move |s| s.split_at(mid))
}

fn split_at_one(s: &[u8]) -> (&[u8], &[u8]) {
    s.split_at(1)
}

pub fn split_fndef<'a>(r: Ref<'a, [u8]>) -> (Ref<'a, [u8]>, Ref<'a, [u8]>) {
    Ref::map_split(r, split_at_one)
}
"#;
    let cap = Capture::new(src);
    let out = cap
        .command()
        .arg("--experimental-tree-borrows")
        .arg("--panic=abort")
        .arg("--select=<core::cell::Ref<'_, [u8]> as SplitByteSlice>::split_at_unchecked")
        .arg("--select=<core::cell::RefMut<'_, [u8]> as SplitByteSlice>::split_at_unchecked")
        .arg("--select=split_str")
        .arg("--select=split_fn_move_closure")
        .arg("--select=split_fndef")
        .output()
        .unwrap();
    assert!(out.status.success(), "map_split capture failed:\n{}\n{}", stdout(&out), stderr(&out));
    let manifest = cap.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 3);
    let bodies = manifest["program"]["bodies"].as_array().expect("bodies");
    assert!(
        bodies.iter().any(|b| {
            b["identity"].as_str().unwrap_or("").contains("split_at_unchecked::{closure#0}")
        }),
        "expected closure body in manifest: {manifest}"
    );
    let lean = cap.lean_source();
    assert!(lean.contains("Trusted.MirAst.CoreCallOp.cellGet"), "{lean}");
    assert!(lean.contains("Trusted.MirAst.CoreCallOp.cellReplace"), "{lean}");
    assert!(lean.contains("Trusted.MirAst.CoreCallOp.panicAbort"), "{lean}");

    // Fail-closed controls:
    // 1. Default Profile v2 (without --experimental-tree-borrows) refuses.
    let v2_cap = Capture::new(src);
    let v2_out = v2_cap.command().arg("--panic=abort").arg("--select=split_str").output().unwrap();
    assert_eq!(v2_out.status.code(), Some(1), "Profile v2 must refuse Ref::map_split");
    assert_eq!(status(&v2_out)["status"], "unsupported");
    v2_cap.assert_no_capture_artifacts();

    // 2. `-Cpanic=unwind` under Tree Borrows refuses.
    let unwind_cap = Capture::new(src);
    let unwind_out = unwind_cap
        .command()
        .arg("--experimental-tree-borrows")
        .arg("--panic=unwind")
        .arg("--select=split_str")
        .output()
        .unwrap();
    assert_eq!(unwind_out.status.code(), Some(1), "-Cpanic=unwind must refuse Ref::map_split");
    assert_eq!(status(&unwind_out)["status"], "unsupported");
    assert!(
        status(&unwind_out).to_string().contains("cleanup block")
            || status(&unwind_out).to_string().contains("-Cpanic=abort"),
        "expected unwind/cleanup refusal diagnostic: {}",
        status(&unwind_out)
    );
    unwind_cap.assert_no_capture_artifacts();

    // 3. Passing a closure to an unmodeled sysroot `Ref` combinator
    // (`Ref::map`) still fails closed as a closure escape.
    let escape_src = br#"
use core::cell::Ref;
pub fn selected<'a>(r: Ref<'a, [u8]>, mid: usize) -> Ref<'a, [u8]> {
    Ref::map(r, |s| &s[..mid])
}
"#;
    let esc_cap = Capture::new(escape_src);
    let esc_out = esc_cap
        .selected_command()
        .arg("--experimental-tree-borrows")
        .arg("--panic=abort")
        .output()
        .unwrap();
    assert_eq!(esc_out.status.code(), Some(1), "Ref::map closure must fail closed");
    assert!(
        status(&esc_out).to_string().contains("closure value escapes into a call"),
        "expected closure escape diagnostic: {}",
        status(&esc_out)
    );
    esc_cap.assert_no_capture_artifacts();
}

#[test]
fn x86_entry_features_are_separate_from_unsafe_contracts() {
    let ok = Capture::new(br#"
        #[target_feature(enable = "avx2")]
        pub fn selected(x: u64) -> u64 { x }
        #[target_feature(enable = "avx512f")]
        pub unsafe fn wider(x: u64) -> u64 { selected(x) }
    "#);
    let output = ok.command().arg("--scope=crate").output().unwrap();
    assert!(output.status.success(), "{}", stderr(&output));
    let manifest = ok.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    assert_eq!(bodies.len(), 2);
    for (name, feature, safety) in [("selected", "avx2", false), ("wider", "avx512f", true)] {
        let body = bodies.iter().find(|b|
            b["identity"].as_str().unwrap().ends_with(name)).unwrap();
        assert_eq!(body["target_feature"], serde_json::json!([feature]));
        assert_eq!(body["is_unsafe"], safety);
    }
    let lean = ok.lean_source();
    assert!(lean.contains("targetFeature := .avx2"));
    assert!(lean.contains("targetFeature := .avx512f"));

    for caller in ["", "#[target_feature(enable = \"avx2\")]"] {
        let src = format!(r#"
            #[target_feature(enable = "avx512f")]
            fn wide() {{}}
            {caller}
            pub fn selected() {{ unsafe {{ wide() }} }}
        "#);
        let bad = Capture::new(src.as_bytes());
        let output = bad.command().arg("--scope=crate").output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        let failure = status(&output);
        assert!(failure.to_string().contains("does not establish target-feature"), "{failure}");
        bad.assert_no_capture_artifacts();
    }
}

#[test]
fn dispatch_requires_the_correct_detector_on_every_path() {
    let source = r#"
        #[target_feature(enable = "avx2")]
        fn narrow(x: u64) -> u64 { x }
        #[target_feature(enable = "avx512f")]
        fn wide(x: u64) -> u64 { x }

        pub fn selected(x: u64) -> u64 {
            if { std::is_x86_feature_detected!("avx512f") } {
                return unsafe { wide(x) };
            }
            if std::is_x86_feature_detected!("avx2") {
                return unsafe { narrow(x) };
            }
            x
        }
    "#;
    let good = Capture::new(source.as_bytes());
    let output = good.command().arg("--scope=crate").output().unwrap();
    assert!(output.status.success(), "{} {}", stdout(&output), stderr(&output));
    let lean = good.lean_source();
    assert!(lean.contains("x86Detect .avx512f false"));
    assert!(lean.contains("x86Detect .avx2 false"));

    for bad in [
        source.replace("narrow(x)", "wide(x)"),
        source.replace("std::is_x86", "!std::is_x86"),
        source.replace("std::is_x86", "x == 0 || std::is_x86"),
    ] {
        let fixture = Capture::new(bad.as_bytes());
        let output = fixture.command().arg("--scope=crate").output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        let failure = status(&output);
        assert!(failure.to_string().contains("does not establish target-feature"), "{failure}");
        fixture.assert_no_capture_artifacts();
    }
}

/// The calls that a build with avx2 or avx512f makes without any detection.
const COMPILE_TIME_DISPATCH: &str = r#"
    #[cfg(target_feature = "avx2")]
    use core::arch::x86_64::*;
    #[cfg(target_feature = "avx2")]
    pub fn acc(a: __m256i) -> __m256i { unsafe { _mm256_add_epi64(a, a) } }

    #[target_feature(enable = "avx2")]
    fn narrow(x: u64) -> u64 { x }
    #[target_feature(enable = "avx512f")]
    fn wide(x: u64) -> u64 { x }

    pub fn selected(x: u64) -> u64 {
        if cfg!(target_feature = "avx512f") {
            return unsafe { wide(x) };
        }
        if cfg!(target_feature = "avx2") {
            return unsafe { narrow(x) };
        }
        x
    }
"#;

#[test]
fn build_target_feature_is_recorded_and_selects_cfg() {
    for (feature, literals) in
        [(None, ["0", "0"]), (Some("avx2"), ["0", "1"]), (Some("avx512f"), ["1", "1"])]
    {
        let fixture = Capture::new(COMPILE_TIME_DISPATCH.as_bytes());
        let mut command = fixture.command();
        command.arg("--scope=crate");
        if let Some(feature) = feature {
            command.arg("--target-feature").arg(feature);
        }
        let output = command.output().unwrap();
        assert!(output.status.success(), "{} {}", stdout(&output), stderr(&output));
        let manifest = fixture.manifest();
        // Without the option the members are left out, not null.
        for part in ["configuration", "program"] {
            let recorded = manifest[part].as_object().unwrap().get("target_feature");
            assert_eq!(recorded, feature.map(serde_json::Value::from).as_ref(), "{part}");
        }
        assert_eq!(manifest["program"]["mir_profile_version"], 2);
        // Both builds enable the AVX2 cfg. Check the actual intrinsic so
        // dropping the function cannot count as successful capture.
        let acc = manifest["program"]["bodies"]
            .as_array()
            .unwrap()
            .iter()
            .find(|b| b["identity"] == "rust-path-v1::acc");
        assert_eq!(acc.is_some(), feature.is_some(), "{feature:?}");
        if let Some(body) = acc {
            assert!(body.get("target_feature").is_none(), "{body}");
            let op = &body["blocks"][0]["terminator"]["op"];
            assert_eq!(op["kind"], "simd_add", "{body}");
            assert_eq!(op["ty"]["lanes"], 4, "{body}");
        }
        let lean = fixture.lean_source();
        let program = lean.split("def program :").nth(1).unwrap();
        match feature {
            Some(feature) => {
                assert!(program.contains(&format!("targetFeature := .{feature},\n")), "{program}")
            }
            None => assert!(!program.contains("targetFeature"), "{program}"),
        }
        // `cfg!` became these constants, first for avx512f and then for avx2.
        let bits: Vec<_> = lean
            .split("MirTy.bool (Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 ")
            .skip(1)
            .map(|rest| rest.split(')').next().unwrap())
            .collect();
        assert_eq!(bits, literals, "{feature:?}");
    }
}

#[test]
fn build_target_feature_covers_requirements_up_to_its_own() {
    for (build, callee, admitted) in [
        (None, "avx2", false),
        (Some("avx2"), "avx2", true),
        (Some("avx2"), "avx512f", false),
        (Some("avx512f"), "avx2", true),
        (Some("avx512f"), "avx512f", true),
    ] {
        let source = format!(
            r#"
            #[target_feature(enable = "{callee}")]
            fn backend(x: u64) -> u64 {{ x }}
            pub fn selected(x: u64) -> u64 {{ unsafe {{ backend(x) }} }}
        "#
        );
        let fixture = Capture::new(source.as_bytes());
        let mut command = fixture.command();
        command.arg("--scope=crate");
        if let Some(build) = build {
            command.arg("--target-feature").arg(build);
        }
        let output = command.output().unwrap();
        let case = format!("{build:?} {callee}");
        if admitted {
            assert!(output.status.success(), "{case}: {}", stderr(&output));
        } else {
            assert_eq!(output.status.code(), Some(1), "{case}: {output:?}");
            let failure = status(&output).to_string();
            assert!(failure.contains("does not establish target-feature"), "{case}: {failure}");
            fixture.assert_no_capture_artifacts();
        }
    }
}

/// A function that the build compiles with a feature may use its intrinsics
/// without an attribute of its own, as it may call functions that need it.
#[cfg(target_arch = "x86_64")]
#[test]
fn build_target_feature_covers_intrinsics_up_to_its_own() {
    let add = |bits, attribute| {
        format!(
            "use core::arch::x86_64::*;\n{attribute}\n\
             pub fn selected(a: __m{bits}i, b: __m{bits}i) -> __m{bits}i {{\n\
                 unsafe {{ _mm{bits}_add_epi64(a, b) }}\n\
             }}\n"
        )
    };
    for (build, bits, attribute, missing) in [
        (None, 256, "", Some("avx2")),
        (None, 256, r#"#[target_feature(enable = "avx2")]"#, None),
        (Some("avx2"), 256, "", None),
        (Some("avx2"), 512, "", Some("avx512f")),
        (Some("avx2"), 512, r#"#[target_feature(enable = "avx2")]"#, Some("avx512f")),
        (Some("avx2"), 512, r#"#[target_feature(enable = "avx512f")]"#, None),
        (Some("avx512f"), 256, "", None),
        (Some("avx512f"), 512, "", None),
        (Some("avx512f"), 512, r#"#[target_feature(enable = "avx2")]"#, None),
    ] {
        let fixture = Capture::new(add(bits, attribute).as_bytes());
        let mut command = fixture.command();
        command.arg("--scope=crate");
        if let Some(build) = build {
            command.arg("--target-feature").arg(build);
        }
        let output = command.output().unwrap();
        let case = format!("{build:?} {bits} {attribute}");
        if let Some(missing) = missing {
            assert_eq!(output.status.code(), Some(1), "{case}: {output:?}");
            let failure = status(&output).to_string();
            let wanted = format!("requires target-feature {missing}");
            assert!(failure.contains(&wanted), "{case}: {failure}");
            fixture.assert_no_capture_artifacts();
            continue;
        }
        assert!(output.status.success(), "{case}: {}", stderr(&output));
        // The record that makes the build an assumption stays, and the body
        // claims no more than its attribute.
        let program = &fixture.manifest()["program"];
        assert_eq!(program["target_feature"].as_str(), build, "{case}");
        let body = &program["bodies"][0];
        assert_eq!(body["target_feature"].is_null(), attribute.is_empty(), "{case}: {body}");
        assert_eq!(body["blocks"][0]["terminator"]["op"]["kind"], "simd_add", "{case}: {body}");
    }
}

#[test]
fn build_target_feature_is_a_closed_option_of_sequential_crates() {
    // No sign, list, other name, or second value reaches rustc.
    for args in [
        &["--target-feature="][..],
        &["--target-feature=+avx2"],
        &["--target-feature=-avx2"],
        &["--target-feature=avx2,avx512f"],
        &["--target-feature=avx"],
        &["--target-feature=avx512vl"],
        &["--target-feature=baseline"],
        &["--target-feature=avx2", "--target-feature=avx512f"],
        &["--target-cpu=native"],
        &["--target-feature=avx2", "--stdlib-crate=core"],
        &["--target-feature=avx2", "--concurrent"],
    ] {
        let fixture = Capture::new(COMPILE_TIME_DISPATCH.as_bytes());
        let output = fixture.command().arg("--scope=crate").args(args).output().unwrap();
        assert_eq!(output.status.code(), Some(2), "{args:?}: {output:?}");
        assert_eq!(status(&output)["status"], "tool_failed", "{args:?}");
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn builtin_cfgs_cannot_be_forged() {
    let refused = |header: &str, cfg: Option<&str>, kind: &str| {
        let fixture = Capture::new(format!("{header}{COMPILE_TIME_DISPATCH}").as_bytes());
        let mut command = fixture.command();
        command.arg("--scope=crate");
        if let Some(cfg) = cfg {
            command.arg("--cfg").arg(cfg);
        }
        let output = command.output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{header} {cfg:?}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], kind, "{header} {cfg:?}: {failure}");
        fixture.assert_no_capture_artifacts();
        format!("{failure}{}", stderr(&output))
    };
    // rustc denies these by a lint. A crate that lowers the lint is refused,
    // also when it has nothing to hide.
    let forged = ["target_feature=\"avx2\"", "target_arch=\"aarch64\"", "debug_assertions"];
    for cfg in forged {
        let message = refused("", Some(cfg), "compiler_failed");
        assert!(message.contains("explicit_builtin_cfgs_in_flags"), "{cfg}: {message}");
    }
    for level in ["allow", "warn"] {
        let header = format!("#![{level}(explicit_builtin_cfgs_in_flags)]");
        for cfg in forged.map(Some).into_iter().chain([None]) {
            let message = refused(&header, cfg, "unsupported");
            let expected = format!("`explicit_builtin_cfgs_in_flags` is at level `{level}`");
            assert!(message.contains(&expected), "{cfg:?}: {message}");
        }
    }
    // The lint does not cover the bare name, which would make
    // `cfg!(target_feature)` true. Only the check of the session's cfg does.
    let message = refused("", Some("target_feature"), "unsupported");
    assert!(message.contains("cfg(target_feature) values"), "{message}");
}
