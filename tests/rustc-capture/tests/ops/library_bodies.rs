// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Library functions without a contract, whose calls run the body that the
//! sysroot ships.

use serde_json::Value;

use crate::common::*;

/// The operations of the `CoreCall`s in the body named `identity`.
fn core_ops(manifest: &Value, identity: &str) -> Vec<String> {
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    let identity = format!("rust-path-v1::{identity}");
    let body = bodies.iter().find(|b| b["identity"] == *identity).unwrap();
    let calls = body["blocks"].as_array().unwrap().iter().map(|b| &b["terminator"]);
    calls
        .filter(|t| t["kind"] == "core_call")
        .map(|t| t["op"]["kind"].as_str().unwrap().to_owned())
        .collect()
}

/// The helpers have no `CoreCallOp` of their own. Their bodies bottom out in
/// the integer conversion that a caller passes, in the panic of `unwrap` and
/// `expect`, and in the contracts that remain.
#[test]
fn option_and_result_helpers_run_their_library_bodies() {
    let fixture = Capture::new(
        br#"
        pub fn is_none(o: &Option<Vec<u8>>) -> bool { o.is_none() }
        pub fn is_some(o: Option<Vec<u8>>) -> bool { o.is_some() }
        pub fn as_ref(o: &Option<Vec<u8>>) -> bool { o.as_ref().is_some() }
        pub fn as_mut(o: &mut Option<u32>) { if let Some(x) = o.as_mut() { *x = 1; } }
        pub fn map_fn(o: Option<u32>) -> Option<u64> { o.map(u64::from) }
        pub fn map_local(o: Option<u32>) -> Option<u32> { o.map(flip) }
        fn flip(x: u32) -> u32 { x ^ 7 }
        pub fn ok_or(o: Option<u32>) -> Result<u32, u8> { o.ok_or(3) }
        pub fn ok(r: Result<u32, u8>) -> Option<u32> { r.ok() }
        pub fn expect(r: Result<u32, ()>) -> u32 { r.expect("x") }
        pub fn unwrap(r: Result<u32, u8>) -> u32 { r.unwrap() }
        pub fn unwrap_err(r: Result<u32, u8>) -> u8 { r.unwrap_err() }
        pub fn opt_expect(o: Option<Vec<u8>>) -> Vec<u8> { o.expect("no") }
        pub fn unzip(o: Option<(u32, Vec<u8>)>) -> (Option<u32>, Option<Vec<u8>>) { o.unzip() }
        pub fn from_bool(b: bool) -> i64 { i64::from(b) }
        pub fn into_self(x: Vec<u8>) -> Vec<u8> { x.into() }
        pub struct Metres(u32);
        impl From<u32> for Metres { fn from(x: u32) -> Self { Metres(x) } }
        pub fn into_user(x: u32) -> Metres { x.into() }
        "#,
    );
    let out = fixture.command().args(["--scope=crate", "--panic", "abort"]).output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fixture.manifest();
    for (name, ops) in [
        ("is_none", &[][..]),
        ("is_some", &[]),
        ("as_ref", &["option_is_some"]),
        ("as_mut", &[]),
        ("map_fn", &["int_from"]),
        ("map_local", &[]),
        ("ok_or", &[]),
        ("ok", &[]),
        ("expect", &["panic_abort"]),
        ("unwrap", &["panic_abort"]),
        ("unwrap_err", &["panic_abort"]),
        ("opt_expect", &["panic_abort"]),
        ("unzip", &[]),
        ("from_bool", &[]),
        ("into_self", &[]),
        ("into_user", &[]),
    ] {
        assert_eq!(core_ops(&manifest, name), ops, "{name}");
    }
    // A crate-local function or impl that the library calls is a captured
    // body, called as from the crate's own code.
    for name in ["map_local", "into_user"] {
        let kinds = body_terminator_kinds(&manifest, &format!("rust-path-v1::{name}"));
        assert_eq!(kinds.iter().filter(|k| *k == "call").count(), 1, "{name}: {kinds:?}");
    }
    compile_captured_lean_if_trusted_sources_present(&fixture.output.join("Captured.lean"));
}

/// The helpers work for each payload type that a local may have. An `Option` of
/// a `Range<usize>`, of a struct with references, or of a reference to a
/// reference, which `as_ref` returns for a reference, is a payload enum.
#[test]
fn option_helpers_take_any_payload_of_a_local() {
    let mut source = String::from(
        "pub enum Small { A, B }\n\
         pub struct Plain { pub a: u8, pub b: u32 }\n\
         pub struct Slot<'a> { pub bytes: &'a [u8], pub at: usize }\n",
    );
    let payloads = [
        "u8",
        "bool",
        "()",
        "Small",
        "Plain",
        "(u8, u32)",
        "Vec<u8>",
        "Box<u32>",
        "Option<u8>",
        "Result<u8, u32>",
        "core::ops::Range<usize>",
        "&'a u8",
        "&'a mut Vec<u8>",
        "&'a str",
        "Option<&'a [u8]>",
        "Slot<'a>",
    ];
    for (i, t) in payloads.iter().enumerate() {
        source.push_str(&format!(
            "pub fn is_none_{i}<'a>(o: &Option<{t}>) -> bool {{ o.is_none() }}\n\
             pub fn as_ref_{i}<'a>(o: &Option<{t}>) -> bool {{ o.as_ref().is_some() }}\n\
             fn one_{i}<'a>(_x: {t}) -> u8 {{ 1 }}\n\
             pub fn map_{i}<'a>(o: Option<{t}>) -> Option<u8> {{ o.map(one_{i}) }}\n\
             pub fn take_{i}<'a>(o: &mut Option<{t}>) -> Option<{t}> {{ o.take() }}\n\
             pub fn unwrap_{i}<'a>(o: Option<{t}>) -> {t} {{ o.unwrap() }}\n"
        ));
    }
    let fixture = Capture::new(source.as_bytes());
    let out = fixture.command().args(["--scope=crate", "--panic=abort"]).output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    compile_captured_lean_if_trusted_sources_present(&fixture.output.join("Captured.lean"));
}

/// The errors that an integer or slice conversion returns print themselves with
/// `core` code only, so `unwrap` and `expect` on them panic. Any other error
/// type, even one with the same layout, may run the crate's own `Debug` impl
/// first. The model has no step for that, so such a call is refused.
#[test]
fn only_errors_with_a_core_debug_impl_panic_plainly() {
    let source = r#"
        use core::{array::TryFromSliceError, num::TryFromIntError};
        #[derive(Debug)]
        pub enum Kind { A, B, C, D, E, F }
        #[derive(Debug)]
        pub struct LocalError(pub Kind);

        pub fn int(r: Result<u8, TryFromIntError>) -> u8 { r.expect("fits") }
        pub fn int_ref(r: Result<&u8, TryFromIntError>) -> &u8 { r.unwrap() }
        pub fn slice(r: Result<u8, TryFromSliceError>) -> u8 { r.unwrap() }
        pub fn ok_side(r: Result<u8, LocalError>) -> LocalError { r.unwrap_err() }

        pub fn local(r: Result<u8, LocalError>) -> u8 { r.unwrap() }
        pub fn local_expect(r: Result<u8, LocalError>) -> u8 { r.expect("ok") }
        pub fn local_ref(r: Result<u8, &TryFromIntError>) -> u8 { r.unwrap() }
        "#;
    // Select the functions, because the derived `Debug` impls do not capture.
    let plain = ["int", "int_ref", "slice", "ok_side"];
    let fixture = Capture::new(source.as_bytes());
    let mut command = fixture.command();
    command.args(["--panic", "abort"]).args(plain.map(|name| format!("--select={name}")));
    let out = command.output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fixture.manifest();
    for name in plain {
        assert!(core_ops(&manifest, name).contains(&"panic_abort".into()), "{name}");
    }
    for name in ["local", "local_expect", "local_ref"] {
        let fixture = Capture::new(source.as_bytes());
        let select = format!("--select={name}");
        let out = fixture.command().args(["--panic", "abort", &select]).output().unwrap();
        assert_refused(name, &fixture, &out, "in library function `core::result::Result::<T, E>::");
    }
}

/// `Option::is_none` keeps its contract for a payload that the contract covers.
/// The library body runs only where there is none.
#[test]
fn a_contract_takes_precedence_over_the_library_body() {
    let fixture = Capture::new(
        b"pub fn int(o: &Option<u32>) -> bool { o.is_none() }\n\
          pub fn vec(o: &Option<Vec<u32>>) -> bool { o.is_none() }\n\
          pub fn conv(x: u8) -> u32 { x.into() }\n",
    );
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fixture.manifest();
    assert_eq!(core_ops(&manifest, "int"), ["option_is_none"]);
    assert_eq!(core_ops(&manifest, "vec"), [""; 0]);
    assert_eq!(core_ops(&manifest, "conv"), ["int_from"]);
}

/// Every local that a library body adds lives only for its call, so that a
/// call in a loop starts from fresh locals each time.
#[test]
fn library_locals_live_for_one_call() {
    let fixture = Capture::new(
        b"fn step(x: u32) -> u32 { x ^ 1 }\n\
          pub fn selected(mut o: Option<u32>, n: u32) -> Option<u32> {\n\
              let mut i = 0;\n\
              while i < n { o = o.map(step); i += 1; }\n\
              o\n\
          }\n",
    );
    let out = fixture.selected_command().output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fixture.manifest();
    let body = &manifest["program"]["bodies"][0];
    let blocks = body["blocks"].as_array().unwrap();
    let marked = |kind: &str| -> std::collections::BTreeSet<u64> {
        let statements = blocks.iter().flat_map(|b| b["statements"].as_array().unwrap());
        statements.filter(|s| s["kind"] == kind).map(|s| s["local"].as_u64().unwrap()).collect()
    };
    let (live, dead) = (marked("storage_live"), marked("storage_dead"));
    assert_eq!(live, dead);
    // The function's own locals are `_0` to `_13`. Of the others, only the
    // argument of the direct call to `step` has no markers. It is assigned
    // right before the call that moves it.
    let locals = body["local_tys"].as_array().unwrap().len() as u64;
    let unmarked: Vec<u64> = (14..locals).filter(|l| !live.contains(l)).collect();
    assert_eq!(unmarked, [locals - 1], "{body}");
}

#[test]
fn refuses_library_functions_outside_the_fragment() {
    for (name, source, expected) in [
        // Only a safe function runs its body: an `unsafe fn` has caller
        // obligations that need a contract to state them.
        (
            "unsafe-function",
            &b"pub fn selected(o: Option<u32>) -> u32 { unsafe { o.unwrap_unchecked() } }\n"[..],
            "unsupported core/alloc call `core::option::Option::<T>::unwrap_unchecked`",
        ),
        // Its body reads the payload through a raw pointer.
        (
            "raw-pointer-body",
            b"pub fn selected(o: &Option<u32>) -> usize { o.as_slice().len() }\n",
            "body mixes reference and raw-pointer locals",
        ),
        // Its body calls a function that has neither a contract nor a body in
        // the list. The error names the call in the crate and the chain.
        (
            "unsupported-call-inside",
            b"pub fn selected(o: &mut Option<u32>) -> u32 { *o.insert(3) }\n",
            "bb0 terminator: in library function `core::option::Option::<T>::insert`: \
             unsupported core/alloc call",
        ),
        (
            "function-not-listed",
            b"pub fn selected(x: u8) -> char { char::from(x) }\n",
            "unsupported core/alloc call `core::char::convert::<impl \
             core::convert::From<u8> for char>::from`",
        ),
        // The callee depends on `T`, so there is no body to run. The refusal
        // is that of the generic function.
        (
            "generic-caller",
            b"pub fn selected<T: IntoIterator>(x: T) -> bool {\n\
                  x.into_iter().next().is_some()\n\
              }\n",
            "generic functions require quantified instantiation obligations",
        ),
    ] {
        let fixture = Capture::new(source);
        let out = fixture.selected_command().args(["--panic", "abort"]).output().unwrap();
        assert_refused(name, &fixture, &out, expected);
    }
}

/// The checks of a call's arguments are part of the Tree Borrows and concurrent
/// models, so no call is replaced there.
#[test]
fn other_models_keep_library_calls_refused() {
    let source = b"pub fn selected(o: Option<u32>) -> Option<u64> { o.map(u64::from) }\n";
    for mode in ["--experimental-tree-borrows", "--concurrent"] {
        let fixture = Capture::new(source);
        let out = fixture.selected_command().arg(mode).output().unwrap();
        let expected = "unsupported core/alloc call `core::option::Option::<T>::map`";
        assert_refused(mode, &fixture, &out, expected);
    }
}

/// A refusal inside a library body is one site of the report, at the call in
/// the crate that runs the body.
#[test]
fn report_attributes_library_refusals_to_the_call() {
    let fixture = Capture::new(
        b"pub fn selected(o: &mut Option<u32>) -> u32 {\n    *o\n        .insert(3)\n}\n",
    );
    let scan = fixture
        .selected_command()
        .args(["--panic", "abort", "--report-unsupported"])
        .output()
        .unwrap();
    let result = status(&scan);
    let sites = result["report"]["by_item"]["selected"].as_array().unwrap();
    assert_eq!(sites.len(), 1, "{result}");
    assert_eq!(sites[0]["site"], "bb0 terminator");
    assert_eq!(sites[0]["callee"], "core::option::Option::<T>::insert");
    assert!(sites[0]["location"].as_str().unwrap().contains("input.rs:2:"), "{result}");
}
