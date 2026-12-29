// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Library functions without a contract, whose calls run the body that the
//! sysroot ships.

use std::collections::BTreeMap;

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
        pub fn map_closure(o: Option<u32>) -> Option<u32> { o.map(|x| x ^ 7) }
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
        ("map_closure", &[]),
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
    // A crate-local function, closure, or impl that the library calls is a
    // captured body, called as from the crate's own code.
    for name in ["map_local", "map_closure", "into_user"] {
        let kinds = body_terminator_kinds(&manifest, &format!("rust-path-v1::{name}"));
        assert_eq!(kinds.iter().filter(|k| *k == "call").count(), 1, "{name}: {kinds:?}");
    }
    compile_captured_lean_if_trusted_sources_present(&fixture.output.join("Captured.lean"));
}

/// The helpers work for each payload type without references that a local may
/// have.
#[test]
fn option_helpers_take_any_payload_of_a_local() {
    let mut source =
        String::from("pub enum Small { A, B }\npub struct Plain { pub a: u8, pub b: u32 }\n");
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
    ];
    for (i, t) in payloads.iter().enumerate() {
        source.push_str(&format!(
            "pub fn is_none_{i}(o: &Option<{t}>) -> bool {{ o.is_none() }}\n\
             pub fn as_ref_{i}(o: &Option<{t}>) -> bool {{ o.as_ref().is_some() }}\n\
             fn one_{i}(_x: {t}) -> u8 {{ 1 }}\n\
             pub fn map_{i}(o: Option<{t}>) -> Option<u8> {{ o.map(one_{i}) }}\n\
             pub fn take_{i}(o: &mut Option<{t}>) -> Option<{t}> {{ o.take() }}\n\
             pub fn unwrap_{i}(o: Option<{t}>) -> {t} {{ o.unwrap() }}\n"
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
        // The body of an `unsafe` function that is a part of a safe one. It
        // leaves an `assume` in `insert`, and an access through a raw pointer
        // in `as_slice`.
        (
            "unsafe-part",
            b"pub fn selected(o: &mut Option<u32>) -> u32 { *o.insert(3) }\n",
            "unsupported core/alloc call `core::option::Option::<T>::insert`; its body could not \
             replace the call: its MIR holds the body of the unsafe \
             `core::option::Option::<T>::unwrap_unchecked`",
        ),
        (
            "unsafe-part-raw-pointer",
            b"pub fn selected(o: &Option<u32>) -> usize { o.as_slice().len() }\n",
            "its MIR holds the body of the unsafe `core::",
        ),
        // The error names the call in the crate and the chain.
        (
            "unsupported-call-inside",
            b"pub fn selected(o: Option<&String>) -> Option<String> { o.cloned() }\n",
            "bb0 terminator: in library function `core::option::Option::<&T>::cloned`: \
             unsupported core/alloc call `<alloc::string::String as core::clone::Clone>::clone`",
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

/// Capture replaces a call of each of these functions, but refuses what the
/// body needs: a type that the model does not have, or a function with an
/// unsafe part. Every other listed function has a program that runs
/// (`every_function_has_a_program` in `anneal-rustc-capture`).
#[test]
fn refuses_library_functions_that_need_more_than_the_model_has() {
    let fixture = Capture::new(
        br#"
        #![feature(option_into_flat_iter)]
        pub fn flat_iter(o: Option<[u8; 2]>) -> bool { o.into_flat_iter().next().is_some() }
        pub fn result_iter(r: &Result<u32, u8>) -> bool { r.iter().next().is_some() }
        pub fn result_iter_mut(r: &mut Result<u32, u8>) -> bool { r.iter_mut().next().is_some() }
        pub fn insert_value(o: &mut Option<u32>) -> u32 { *o.get_or_insert(3) }
        pub fn insert_default(o: &mut Option<u32>) -> u32 { *o.get_or_insert_default() }
        "#,
    );
    let out = fixture
        .command()
        .args(["--scope=crate", "--panic=abort", "--report-unsupported"])
        .args(["--allow-unstable-feature", "option_into_flat_iter"])
        .output()
        .unwrap();
    let result = status(&out);
    let mut refused: BTreeMap<_, _> = result["unsupported"]
        .as_array()
        .unwrap()
        .iter()
        .map(|item| (item["path"].as_str().unwrap(), item["reason"].as_str().unwrap()))
        .collect();
    for (name, reason) in [
        ("flat_iter", "unsupported type: std::option::OptionFlatten<"),
        ("result_iter", "unsupported type: std::result::Iter<"),
        ("result_iter_mut", "unsupported type: std::result::IterMut<"),
        ("insert_value", "holds the body of the unsafe `core::option::Option::<T>::unwrap_unch"),
        ("insert_default", "holds the body of the unsafe `core::option::Option::<T>::unwrap_unch"),
    ] {
        let found = refused.remove(name).unwrap_or_else(|| panic!("{name}: {result}"));
        assert!(found.contains(reason), "{name}: {found}");
    }
    assert_eq!(refused, BTreeMap::new());
}

/// A function item that a function is generic over is called without its trait.
/// A function pointer decides at run time which function it calls.
#[test]
fn function_items_are_called_without_their_trait() {
    let source = "
        fn double(x: u32) -> u32 { x.wrapping_mul(2) }
        fn once<F: FnOnce(u32) -> u32>(f: F, x: u32) -> u32 { f(x) }
        fn shared<F: Fn(u32) -> u32>(f: &F, x: u32) -> u32 { f(x) }
        fn unique<F: FnMut(u32) -> u32>(mut f: F, x: u32) -> u32 { f(x) }
    ";
    let calls = ["once(double, x)", "shared(&double, x)", "unique(double, x)"];
    let trait_call = "unsupported core/alloc call `core::ops::function::Fn";
    for call in calls {
        let source = format!("{source}pub fn selected(x: u32) -> u32 {{ {call} }}\n");
        let fixture = Capture::new(source.as_bytes());
        let out = fixture.selected_command().output().unwrap();
        assert!(out.status.success(), "{call}: {}\n{}", stdout(&out), stderr(&out));
        let manifest = fixture.manifest();
        let bodies = manifest["program"]["bodies"].as_array().unwrap();
        let callees = bodies.iter().map(|body| {
            let blocks = body["blocks"].as_array().unwrap().iter();
            blocks.filter(|b| b["terminator"]["kind"] == "call").count()
        });
        // `selected` calls the generic function, and that calls `double`.
        assert_eq!(callees.sum::<usize>(), 2, "{call}: {manifest}");
        compile_captured_lean_if_trusted_sources_present(&fixture.output.join("Captured.lean"));
        for mode in ["--experimental-tree-borrows", "--concurrent"] {
            let fixture = Capture::new(source.as_bytes());
            let out = fixture.selected_command().arg(mode).output().unwrap();
            assert_refused(call, &fixture, &out, trait_call);
        }
    }
    let pointer = "once(double as fn(u32) -> u32, x)";
    let source = format!("{source}pub fn selected(x: u32) -> u32 {{ {pointer} }}\n");
    let fixture = Capture::new(source.as_bytes());
    let out = fixture.selected_command().output().unwrap();
    assert_refused(pointer, &fixture, &out, trait_call);
}

/// A constructor is a function item as well, but it has no body to call. The
/// refusal names it, not the trait.
#[test]
fn constructors_are_no_functions_to_call() {
    let constructor = "lacks an extractable callable MIR body";
    for (source, expected) in [
        (
            "pub fn f(o: Option<u32>) -> Option<Option<u32>> { o.map(Some) }",
            "unsupported core/alloc call `core::option::Option::Some`",
        ),
        ("pub struct M(pub u32); pub fn f(o: Option<u32>) -> Option<M> { o.map(M) }", constructor),
        (
            "pub enum E { A(u32), B } pub fn f(o: Option<u32>) -> Option<E> { o.map(E::A) }",
            constructor,
        ),
    ] {
        let fixture = Capture::new(source.as_bytes());
        let out = fixture.command().arg("--scope=crate").output().unwrap();
        assert_refused(source, &fixture, &out, expected);
    }
}

/// An impl that `--exclude-trait` leaves out has no captured body, so a library
/// body must not call it. This holds for the call that a failed `unwrap` makes
/// to print the error, too.
#[test]
fn library_bodies_call_no_excluded_impl() {
    let types = "
        #![allow(deprecated)]
        use core::{error::Error, fmt};
        pub struct E(u32);
        impl fmt::Debug for E {
            fn fmt(&self, _: &mut fmt::Formatter<'_>) -> fmt::Result { Ok(()) }
        }
        impl fmt::Display for E {
            fn fmt(&self, _: &mut fmt::Formatter<'_>) -> fmt::Result { Ok(()) }
        }
        impl Error for E { fn description(&self) -> &str { \"x\" } }
        fn flip(e: E) -> u32 { e.0 ^ 7 }
    ";
    let excluded = ["core::error::Error", "core::fmt::Debug", "core::fmt::Display"];
    let excluded = excluded.map(|name| format!("--exclude-trait={name}"));
    let item = "references excluded item";
    for (name, function, refusal) in [
        ("no impl", "f(o: Option<E>) -> Option<u32> { o.map(flip) }", None),
        (
            "unwrap",
            "f(r: Result<u32, E>) -> u32 { r.unwrap() }",
            Some("may run an excluded impl of `core::fmt::Debug` for `E`"),
        ),
        (
            "method",
            "f<'a>(o: Option<&'a E>) -> Option<&'a str> { o.map(<E as Error>::description) }",
            Some(item),
        ),
        (
            "closure",
            "f<'a>(o: Option<&'a E>) -> Option<&'a str> { o.map(|e| e.description()) }",
            Some(item),
        ),
    ] {
        let fixture = Capture::new(format!("{types}pub fn {function}\n").as_bytes());
        let mut command = fixture.command();
        let out = command.args(["--scope=crate", "--panic=abort"]).args(&excluded).output();
        let out = out.unwrap();
        match refusal {
            None => assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out)),
            Some(expected) => assert_refused(name, &fixture, &out, expected),
        }
    }
}

/// The model tests that the `&mut` arguments of a call are disjoint from the
/// others. A call that capture replaces is not tested (`extract/expand.rs`), so
/// no function in the default profile may make a second `&mut` to a place. For
/// a second `&`, see `a_reference_without_a_known_source_keeps_library_calls`.
#[test]
fn no_function_makes_two_mutable_references_to_one_place() {
    let both = "Some(a).map_or(0, |a| { *a = 1; *b = 2; *a })";
    for (name, types, make, expected) in [
        (
            "raw pointer",
            "",
            "let p = &raw mut x; let (a, b) = unsafe { (&mut *p, &mut *p) };",
            "body mixes reference and raw-pointer locals",
        ),
        (
            "transmute",
            "",
            "let a = unsafe { core::mem::transmute::<&mut u32, &'static mut u32>(&mut x) };
             let b = &mut x;",
            "unsupported cast Transmute from Ref { mutability: Mut",
        ),
        (
            "transmute of a shared reference",
            "#![allow(mutable_transmutes)]",
            "let r = &x;
             let a = unsafe { core::mem::transmute::<&u32, &mut u32>(r) };
             let b = unsafe { core::mem::transmute::<&u32, &mut u32>(r) };",
            "unsupported cast Transmute from Ref { mutability: Shared",
        ),
        (
            "MaybeUninit",
            "",
            "let m = core::mem::MaybeUninit::new(&mut x);
             let (a, b) = unsafe { (m.assume_init_read(), m.assume_init_read()) };",
            "MaybeUninit of a type holding a reference or raw pointer is unsupported",
        ),
        (
            "ManuallyDrop",
            "",
            "let mut m = core::mem::ManuallyDrop::new(&mut x);
             let a = unsafe { core::mem::ManuallyDrop::take(&mut m) };
             let b = unsafe { core::mem::ManuallyDrop::take(&mut m) };",
            "`core::mem::manually_drop::ManuallyDrop::<T>::take`",
        ),
        (
            "union",
            "pub union U<'a> { a: core::mem::ManuallyDrop<&'a mut u32>, b: usize }",
            "let mut u = U { a: core::mem::ManuallyDrop::new(&mut x) };
             let n = unsafe { u.b };
             let mut v = U { b: n };
             let (a, b) = unsafe { (&mut **u.a, &mut **v.a) };",
            "contains a reference or raw pointer",
        ),
    ] {
        let source =
            format!("{types}\npub fn selected() -> u32 {{ let mut x = 5u32;\n{make}\n{both} }}\n");
        let fixture = Capture::new(source.as_bytes());
        let out = fixture.selected_command().args(["--panic", "abort"]).output().unwrap();
        assert_refused(name, &fixture, &out, expected);
    }
}

/// Nothing says that a reference which an assumed function returns leads to a
/// place of its own. So the calls of a program with such a function keep the
/// test of the model, and one without a contract is refused.
#[test]
fn an_assumed_function_that_returns_a_reference_keeps_library_calls() {
    for (stub, refused) in [
        ("ext(x: &u32) -> u32 { *x }", false),
        ("ext(x: &u32) -> &u32 { x }", true),
        ("ext(x: &mut u32) -> Option<&mut u32> { Some(x) }", true),
        ("ext(x: u32) -> Box<u32> { Box::new(x) }", true),
        ("ext(x: u32) -> Vec<u32> { vec![x] }", true),
    ] {
        let source = format!(
            "pub fn {stub}\npub fn f(o: Option<u32>) -> Option<u64> {{ o.map(u64::from) }}\n"
        );
        let fixture = Capture::new(source.as_bytes());
        let mut command = fixture.command();
        let out = command.args(["--scope=crate", "--assume-stub=ext"]).output().unwrap();
        if refused {
            let expected = "its body could not replace the call: an assumed function returns a \
                            reference or a buffer";
            assert_refused(stub, &fixture, &out, expected);
        } else {
            assert!(out.status.success(), "{stub}: {}\n{}", stdout(&out), stderr(&out));
        }
    }
}

// The result type has two arms carrying references. RangeFull
// always returns the third, empty arm. Selecting a separate call
// that expands Option::map must preserve this capture.
#[test]
fn full_range_bound_keeps_library_expansion() {
    let source = br#"
        use std::ops::{Bound, RangeBounds, RangeFull};
        pub fn full(r: &RangeFull) -> Bound<Vec<u8>> {
            let f = |k: &u64| k.to_le_bytes().as_ref().to_vec();
            RangeBounds::<u64>::start_bound(r).map(f)
        }
        pub fn mapped(x: Option<u32>) -> Option<u64> { x.map(u64::from) }
    "#;
    let fixture = Capture::new(source);
    let out = fixture
        .command()
        .args(["--panic=abort", "--select=full", "--select=mapped"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{} {}", stdout(&out), stderr(&out));
    let lean = fixture.lean_source();
    assert!(lean.contains("CoreCallOp.rangeFullBound"));
    assert!(lean.contains("CallVia.boundMap"));
    assert_eq!(core_ops(&fixture.manifest(), "mapped"), ["int_from"]);
}

/// `slice::from_raw_parts` makes a reference from a raw pointer. A `transmute`
/// can give one a longer lifetime, and so can a function that is called through
/// a pointer of another type. Nothing says what else leads to its place then.
/// So no other function of the program may run a library body.
#[test]
fn a_reference_without_a_known_source_keeps_library_calls() {
    let (made, mapped) = ("--select=made", "--select=mapped");
    for function in [
        "const P: *const u8 = &1u8;
         pub unsafe fn made() -> &'static [u8] { unsafe { core::slice::from_raw_parts(P, 1) } }",
        "pub fn made(x: &u8) -> &'static u8 { unsafe { core::mem::transmute(x) } }",
        "pub fn made(f: fn(&u8) -> &'static u8, x: &u8) -> u8 { *f(x) }",
        "pub fn made(f: for<'a> fn(&'a mut &'static u8, &u8), x: &u8) -> u8 {
             let mut slot: &'static u8 = &0;
             f(&mut slot, x);
             *slot
         }",
    ] {
        let source = format!(
            "{function}\npub fn mapped(o: Option<u32>) -> Option<u64> {{ o.map(u64::from) }}"
        );
        for selected in [&[made][..], &[mapped], &[made, mapped]] {
            let fixture = Capture::new(source.as_bytes());
            let out = fixture.command().args(selected).output().unwrap();
            if selected.len() == 1 {
                assert!(out.status.success(), "{selected:?}: {}\n{}", stdout(&out), stderr(&out));
                continue;
            }
            let result = status(&out);
            assert_eq!(result["status"], "unsupported", "{result}");
            let error = result["diagnostics"][0].as_str().unwrap();
            let expected = "in `rust-path-v1::made` holds a reference or a buffer, which may \
                            conflict with another argument of a library function that \
                            `rust-path-v1::mapped` calls";
            assert!(error.contains(expected), "{error}");
            fixture.assert_no_capture_artifacts();
        }
    }
}

/// The Tree Borrows and concurrent models protect the arguments of a call while
/// it runs, so no call is replaced there.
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
        b"pub fn selected(o: Option<&String>) -> Option<String> {\n    o\n        .cloned()\n}\n",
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
    assert_eq!(sites[0]["callee"], "core::option::Option::<&T>::cloned");
    assert!(sites[0]["location"].as_str().unwrap().contains("input.rs:2:"), "{result}");
}
