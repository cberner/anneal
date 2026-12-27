// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Clones and comparisons of library types that call an impl which the crate
//! writes by hand. `captured_element_impls_run` in `tests/itree_diff` checks
//! the results of the captured loops.

use serde_json::json;

use crate::{common::*, targets::captured_for};

/// `S` has hand-written impls, and `D` has derived ones that call them. The
/// model does not follow `Tree` into itself, so its `clone` also calls the impl
/// of the elements.
const TYPES: &str = "use core::cmp::Ordering;\n\
    pub struct S(pub u8);\n\
    impl Clone for S { fn clone(&self) -> S { S(self.0 ^ 1) } }\n\
    impl PartialEq for S { fn eq(&self, other: &S) -> bool { self.0 / 2 == other.0 / 2 } }\n\
    impl Eq for S {}\n\
    impl PartialOrd for S {\n\
        fn partial_cmp(&self, other: &S) -> Option<Ordering> { Some(self.cmp(other)) }\n\
    }\n\
    impl Ord for S {\n\
        fn cmp(&self, other: &S) -> Ordering { (self.0 / 2).cmp(&(other.0 / 2)) }\n\
    }\n\
    #[derive(Clone, PartialEq)]\n\
    pub struct D { pub v: Vec<S>, pub n: usize }\n\
    #[derive(Clone)]\n\
    pub struct Tree { pub children: Vec<Tree> }\n";

/// The capture of the function `selected` in `source`.
fn capture(source: &str) -> serde_json::Value {
    let fixture = Capture::new(format!("{TYPES}{source}\n").as_bytes());
    let out = fixture.selected_command().arg("--panic=abort").output().unwrap();
    assert!(out.status.success(), "{source}\n{}\n{}", stdout(&out), stderr(&out));
    fixture.manifest()
}

/// The places where the body `identity` calls a function of the crate: `call`,
/// or `call_ne` if it negates the result.
fn crate_calls(manifest: &serde_json::Value, identity: &str) -> Vec<String> {
    let mut kinds = body_terminator_kinds(manifest, &format!("rust-path-v1::{identity}"));
    kinds.retain(|kind| kind == "call" || kind == "call_ne");
    kinds
}

#[test]
fn clones_and_comparisons_call_the_impl_of_the_elements() {
    for (source, call) in [
        ("pub fn selected(v: &Vec<S>) -> Vec<S> { v.clone() }", "call"),
        ("pub fn selected(v: &Vec<Vec<S>>) -> Vec<Vec<S>> { v.clone() }", "call"),
        ("pub fn selected(v: &Vec<Tree>) -> Vec<Tree> { v.clone() }", "call"),
        ("pub fn selected(v: &[S]) -> Vec<S> { v.to_vec() }", "call"),
        ("pub fn selected(v: &[S]) -> Vec<S> { Vec::from(v) }", "call"),
        ("pub fn selected(v: &Option<S>) -> Option<S> { v.clone() }", "call"),
        ("pub fn selected(v: &Option<Vec<S>>) -> Option<Vec<S>> { v.clone() }", "call"),
        ("pub fn selected(v: &Result<S, u8>) -> Result<S, u8> { v.clone() }", "call"),
        ("pub fn selected(a: &Vec<S>, b: &Vec<S>) -> bool { a == b }", "call_ne"),
        ("pub fn selected(a: &Vec<S>, b: &Vec<S>) -> bool { a != b }", "call_ne"),
        ("pub fn selected(a: &[S], b: &[S]) -> bool { a == b }", "call_ne"),
        ("pub fn selected(a: &[S], b: &[S]) -> bool { a != b }", "call_ne"),
        ("pub fn selected(a: &Vec<S>, b: &[S]) -> bool { *a == *b }", "call_ne"),
        ("pub fn selected(a: &Option<S>, b: &Option<S>) -> bool { a == b }", "call"),
        ("pub fn selected(a: &Option<S>, b: &Option<S>) -> bool { a != b }", "call"),
        ("pub fn selected(a: &Option<S>, b: &Option<S>) -> Ordering { a.cmp(b) }", "call"),
        ("pub fn selected(a: &Option<&S>, b: &Option<&S>) -> Ordering { a.cmp(b) }", "call"),
    ] {
        let manifest = capture(source);
        assert_eq!(crate_calls(&manifest, "selected"), [call], "{source}");
        let ops = core_calls(&manifest);
        assert!(ops.iter().all(|op| op["kind"] != "structural"), "{source}: {ops:?}");
    }
    let manifest = capture("pub fn selected(a: &D, b: &D) -> bool { *a == b.clone() }");
    for (method, call) in [("clone::Clone>::clone", "call"), ("cmp::PartialEq>::eq", "call_ne")] {
        assert_eq!(crate_calls(&manifest, &format!("<D as core::{method}")), [call], "{method}");
    }
}

/// Each payload is compared by its own impl.
#[test]
fn comparisons_of_results_call_the_impls_of_both_payloads() {
    let manifest =
        capture("pub fn selected(a: &Result<S, u8>, b: &Result<S, u8>) -> bool { a == b }");
    assert_eq!(crate_calls(&manifest, "selected"), ["call"]);
    let eq = json!({"kind": "int", "width": "i8", "signed": false});
    let eq = json!({"kind": "structural", "op": {"kind": "eq", "ty": eq, "is_ne": false}});
    assert!(core_calls(&manifest).contains(&eq), "{:?}", core_calls(&manifest));
}

/// The loops that capture builds take the pointer width from the target.
#[test]
fn captures_clones_and_comparisons_for_a_target_with_32_bit_pointers() {
    let source =
        format!("{TYPES}pub fn selected(a: &Vec<S>, b: &Vec<S>) -> bool {{ a.clone() == *b }}\n");
    let arm = captured_for("armv7-unknown-linux-gnueabihf", &source);
    let calls = crate_calls(&arm.manifest(), "selected");
    let x86 = captured_for("x86_64-unknown-linux-gnu", &source);
    assert_eq!(calls, crate_calls(&x86.manifest(), "selected"));
    assert_eq!(calls.len(), 2, "one loop clones and one compares: {calls:?}");
    compile_captured_lean_if_trusted_sources_present(&arm.output.join("Captured.lean"));
}

/// The contract covers a comparison of slices whose elements have no impl of
/// the crate, also when the library gets there from a `Vec`.
#[test]
fn comparisons_of_different_types_compare_slices() {
    for source in [
        "pub fn selected(a: &Vec<u16>, b: &[u16]) -> bool { *a == *b }",
        "pub fn selected(a: &Vec<u16>, b: &&[u16]) -> bool { *a == *b }",
        "pub fn selected(a: &Vec<u16>, b: &[u16]) -> bool { *b != **a }",
    ] {
        let ops = core_calls(&capture(source));
        let op = ops.iter().find(|op| op["kind"] == "structural").expect(source);
        assert_eq!(op["op"]["ty"]["kind"], "slice", "{source}: {ops:?}");
    }
}

/// An iterator copies references with `Clone`, and so does a derived impl on a
/// struct that borrows its data.
#[test]
fn clones_and_comparisons_of_borrowed_data_copy_the_reference() {
    let manifest = capture(
        "#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]\n\
         pub struct B<'a> { pub words: Option<&'a [u64]>, pub n: usize }\n\
         pub fn selected<'a>(a: &B<'a>, b: &B<'a>) -> bool {\n\
             a.clone() == *b || matches!(a.cmp(b), Ordering::Less)\n\
         }",
    );
    let ops = core_calls(&manifest);
    let mut compared: Vec<_> = ops.iter().filter(|op| op["kind"] == "structural").collect();
    compared.sort_by_key(|op| op["op"]["kind"].as_str());
    let words = json!({"kind": "slice", "elem": {"kind": "int", "width": "i64", "signed": false}});
    let cmp = json!({"kind": "structural", "op": {"kind": "cmp", "ty": words}});
    let eq = json!({"kind": "structural", "op": {"kind": "eq", "ty": words, "is_ne": false}});
    assert_eq!(compared, [&cmp, &eq], "{ops:?}");
}

/// `cmp` of references to references calls the contract for integers.
#[test]
fn cmp_of_references_compares_what_they_point_to() {
    let ops =
        core_calls(&capture("pub fn selected(a: &i32, b: &i32) -> Ordering { Ord::cmp(&a, &b) }"));
    let int = json!({"width": "i32", "signed": true});
    assert_eq!(ops, [json!({"kind": "ref_int_ord_cmp", "int_ty": int})]);
}

/// Of the pointers, only shared references compare by what they point to.
#[test]
fn refuses_cmp_of_other_pointers() {
    for (payload, needle) in [
        ("&mut u8", "`std::cmp::impls::<impl std::cmp::Ord for &mut A>::cmp` is unsupported"),
        ("fn()", "`std::ptr::<impl std::cmp::Ord for F>::cmp` is unsupported"),
        ("*const u8", "is outside the Profile v2 type fragment"),
    ] {
        assert_selected_refused(
            &format!(
                "pub fn selected(a: &Option<{payload}>, b: &Option<{payload}>)\n\
                     -> core::cmp::Ordering {{ a.cmp(b) }}"
            ),
            needle,
        );
    }
}

#[test]
fn refuses_other_library_impls_over_a_hand_written_impl() {
    for (source, needle) in [
        (
            "pub fn selected(v: &[S; 2]) -> [S; 2] { v.clone() }",
            "the `Clone` impl of `S` is not derived",
        ),
        (
            "pub fn selected(v: &(u8, S)) -> (u8, S) { v.clone() }",
            "the `Clone` impl of `S` is not derived",
        ),
        (
            "pub fn selected(a: &(u8, S), b: &(u8, S)) -> bool { a == b }",
            "the `PartialEq` impl of `S` is not derived",
        ),
        (
            "pub fn selected(a: &Box<S>, b: &Box<S>) -> bool { a == b }",
            "the `PartialEq` impl of `S` is not derived",
        ),
        (
            "pub fn selected(a: &Vec<S>, b: &Vec<S>) -> Ordering { a.cmp(b) }",
            "the `Ord` impl of `S` is not derived",
        ),
        (
            "pub fn selected(a: &Vec<S>, b: &[S; 2]) -> bool { a == b }",
            "alloc::vec::partial_eq::<impl core::cmp::PartialEq<[U; N]> for alloc::vec::Vec<T, A>>::eq",
        ),
        ("pub fn selected(a: &std::borrow::Cow<'_, [S]>, b: &Vec<S>) -> bool { a == b }", "Cow"),
    ] {
        assert_selected_refused(&format!("{TYPES}{source}"), needle);
    }
}
