// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Library functions that take a closure: those whose body calls it, and the
//! keyed sort, whose contract replaces it by the field that it reads.

use serde_json::{Value, json};

use crate::common::*;

fn capture(source: &[u8]) -> Capture {
    capture_with(source, &[])
}

fn capture_with(source: &[u8], profile: &[&str]) -> Capture {
    let fixture = Capture::new(source);
    let args = ["--scope=crate", "--panic", "abort"];
    let out = fixture.command().args(args).args(profile).output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    fixture
}

fn body<'a>(manifest: &'a Value, name: &str) -> &'a Value {
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    bodies.iter().find(|b| b["identity"] == format!("rust-path-v1::{name}")).unwrap()
}

/// `rustc` gives a literal behind a reference a constant of its own, which
/// belongs to the closure that it is in.
#[test]
fn a_closure_reads_a_constant_table() {
    let source = br#"
        pub fn table(i: usize, k: u32) -> u32 {
            let f = move |i: usize| { let t: &[u32; 3] = &[1, 2, 3]; t[i] ^ k };
            f(i)
        }
        pub fn nested(i: usize) -> u32 {
            let f = |i: usize| { let g = |j: usize| { let t: &[u32] = &[4, 5]; t[j] }; g(i) };
            f(i)
        }
        fn generic<T: Copy + Into<u32>>(x: T) -> u32 {
            let f = |y: T| { let t: &[u32; 2] = &[6, 7]; t[0] ^ y.into() };
            f(x)
        }
        pub fn in_generic(x: u8) -> u32 { generic(x) }
        "#;
    for profile in [&[][..], &["--experimental-tree-borrows"], &["--concurrent"]] {
        let fixture = capture_with(source, profile);
        let manifest = fixture.manifest();
        for (closure, words) in [
            ("table::{closure#0}", vec![1, 2, 3]),
            ("nested::{closure#0}::{closure#0}", vec![4, 5]),
            ("generic::<u8>::{closure#0}", vec![6, 7]),
        ] {
            let bytes = words.iter().flat_map(|n: &u32| n.to_le_bytes());
            let table: Value = bytes.map(|b| json!({ "kind": "init", "byte": b })).collect();
            let text = body(&manifest, closure).to_string();
            assert!(text.contains(&table.to_string()), "{profile:?} {closure}: {text}");
        }
        compile_captured_lean_if_trusted_sources_present(&fixture.output.join("Captured.lean"));
    }
}

/// Each of these runs the closure of the crate as a captured body, once per
/// item or variant that reaches it.
#[test]
fn library_bodies_call_the_closure_of_the_crate() {
    let fixture = capture(
        br#"
        pub fn map_or(o: Option<u32>) -> u32 { o.map_or(0, |x| x ^ 1) }
        pub fn unwrap_or_else(o: Option<u32>) -> u32 { o.unwrap_or_else(|| 7) }
        pub fn and_then(o: Option<u32>) -> Option<u8> { o.and_then(|x| u8::try_from(x).ok()) }
        pub fn map_err(r: Result<u8, u8>, k: u8) -> Result<u8, u8> { r.map_err(|e| e ^ k) }
        pub fn borrowed(o: Option<u32>, last: &mut u32) -> Option<u32> {
            let mut f = |x: u32| { *last = x; x };
            o.map(&mut f)
        }
        pub fn fold(v: &[u32]) -> u32 { v.iter().fold(0, |a, x| a ^ *x) }
        pub fn for_each(v: &mut [u32], k: u32) { v.iter_mut().for_each(|x| *x = k) }
        pub fn range_fold(n: u32) -> u32 { (0..n).fold(0, |a, x| a ^ x) }
        pub fn find(v: &[u32], k: u32) -> bool { v.iter().find(|x| **x == k).is_some() }
        pub fn find_map(v: &[u32]) -> Option<u8> { v.iter().find_map(|x| u8::try_from(*x).ok()) }
        pub fn any(v: &[u32], k: u32) -> bool { v.iter().any(|x| *x == k) }
        pub fn all(v: &[u32], k: u32) -> bool { v.iter().all(|x| *x == k) }
        pub fn position(v: &[u32], k: u32) -> Option<usize> { v.iter().position(|x| *x == k) }
        pub fn range_find(n: u32, k: u32) -> Option<u32> { (0..n).find(|x| *x == k) }
        pub fn range_position(n: u64) -> Option<usize> { (0..n).position(|x| x == 3) }
        pub fn try_fold(v: &[u32], k: u32) -> bool {
            use std::ops::ControlFlow::{Break, Continue};
            v.iter().try_fold(0, |a, x| if *x == k { Break(a) } else { Continue(a ^ *x) }).is_break()
        }
        pub struct Down(u32);
        impl Iterator for Down {
            type Item = Vec<u8>;
            fn next(&mut self) -> Option<Vec<u8>> {
                if self.0 == 0 { None } else { self.0 -= 1; Some(Vec::new()) }
            }
        }
        pub fn drops_items(n: u32) -> bool { Down(n).any(|v| v.len() == 1) }
        "#,
    );
    let manifest = fixture.manifest();
    for name in [
        "map_or",
        "unwrap_or_else",
        "and_then",
        "map_err",
        "borrowed",
        "fold",
        "for_each",
        "range_fold",
        "find",
        "find_map",
        "any",
        "all",
        "position",
        "range_find",
        "range_position",
        "try_fold",
        "drops_items",
    ] {
        let kinds = body_terminator_kinds(&manifest, &format!("rust-path-v1::{name}"));
        // `drops_items` also calls the `next` of the crate.
        let calls = if name == "drops_items" { 2 } else { 1 };
        assert_eq!(kinds.iter().filter(|k| *k == "call").count(), calls, "{name}: {kinds:?}");
    }
    compile_captured_lean_if_trusted_sources_present(&fixture.output.join("Captured.lean"));
}

/// The contract of a sort gets the slice and the field path of the key.
#[test]
fn a_sort_reads_its_key_off_the_closure() {
    let fixture = capture(
        br#"
        pub struct Row { pub id: (u8, i64), pub name: Vec<u8> }
        #[derive(Clone, Copy)] pub union Word { pub a: u8, pub b: u16 }
        pub fn whole(v: &mut [u32]) { v.sort_unstable_by_key(|x| *x); }
        pub fn field(v: &mut Vec<(u16, u32)>) { v.sort_unstable_by_key(|x| x.0); }
        pub fn pattern(v: &mut [(u16, u32)]) { v.sort_unstable_by_key(|&(_, b)| b); }
        pub fn nested(v: &mut [Row]) { v.sort_unstable_by_key(|r| r.id.1); }
        pub fn through_a_local(v: &mut [(u8, u8)]) { v.sort_unstable_by_key(|x| { let y = *x; y.1 }); }
        pub fn unions(v: &mut [(u8, [Word; 2])]) { v.sort_unstable_by_key(|x| x.0); }
        "#,
    );
    let manifest = fixture.manifest();
    for (name, path) in [
        ("whole", json!([])),
        ("field", json!([0])),
        ("pattern", json!([1])),
        ("nested", json!([0, 1])),
        ("through_a_local", json!([1])),
        ("unions", json!([0])),
    ] {
        let blocks = body(&manifest, name)["blocks"].as_array().unwrap();
        let sorts: Vec<&Value> = blocks
            .iter()
            .map(|b| &b["terminator"])
            .filter(|t| t["op"]["kind"] == "slice_sort_by_key")
            .collect();
        let [sort] = sorts[..] else { panic!("{name}: {sorts:?}") };
        assert_eq!(sort["op"]["path"], path, "{name}");
        assert_eq!(sort["args"].as_array().unwrap().len(), 1, "{name}");
    }
    compile_captured_lean_if_trusted_sources_present(&fixture.output.join("Captured.lean"));
}

#[test]
fn refuses_library_calls_that_do_more_with_a_closure() {
    for (name, source, expected) in [
        (
            "sort-key-with-environment",
            &b"pub fn selected(v: &mut [u32], k: u32) { v.sort_unstable_by_key(|x| *x ^ k) }\n"[..],
            "unsupported key of `sort_unstable_by_key`: the closure captures variables",
        ),
        (
            "sort-key-computed",
            b"pub fn selected(v: &mut [u32]) { v.sort_unstable_by_key(|x| !*x) }\n",
            "the closure does not just copy a field of the element",
        ),
        (
            "sort-key-branches",
            b"pub fn selected(v: &mut [(u8, u8)]) {\n\
                  v.sort_unstable_by_key(|x| if x.0 == 0 { x.1 } else { x.0 })\n\
              }\n",
            "the closure does not just copy a field of the element",
        ),
        (
            "sort-key-function",
            b"fn key(x: &i8) -> i8 { *x }\n\
              pub fn selected(v: &mut [i8]) { v.sort_unstable_by_key(key) }\n",
            "the key function is not a closure",
        ),
        (
            "sort-key-type",
            b"pub fn selected(v: &mut [(bool, u8)]) { v.sort_unstable_by_key(|x| x.0) }\n",
            "the key is not an integer",
        ),
        // The adapter counts an item after its closure has run, and `next`
        // counts it before.
        (
            "any-with-a-count",
            b"pub fn selected(v: &[u32]) -> bool { v.iter().enumerate().any(|(i, x)| *x == 0) }\n",
            "access to the private state of an iterator",
        ),
        (
            "find-with-a-count",
            b"pub fn selected(v: &[u32]) -> bool {\n\
                  v.iter().enumerate().find(|(_, x)| **x == 0).is_some()\n\
              }\n",
            "enum field 0 of type (usize, &'{erased} u32) contains a reference",
        ),
    ] {
        for panic in ["abort", "unwind"] {
            let fixture = Capture::new(source);
            let out = fixture.selected_command().args(["--panic", panic]).output().unwrap();
            assert_refused(name, &fixture, &out, expected);
        }
    }
    // A contract that writes through a reference has no Tree Borrows rule.
    let source = b"pub fn selected(v: &mut [u32]) { v.sort_unstable_by_key(|x| *x) }\n";
    let fixture = Capture::new(source);
    let out = fixture.selected_command().arg("--experimental-tree-borrows").output().unwrap();
    assert_refused("tree-borrows", &fixture, &out, "sort_unstable_by_key");
}
