// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Operations on the elements of a slice
//! (`Trusted.MirSemantics.SliceContracts`) and `get_unchecked` on elements that
//! are not integers.

use serde_json::{Value, json};

use crate::{common::*, targets::captured_for};

fn int(width: &str) -> Value {
    json!({"kind": "int", "width": width, "signed": false})
}

#[test]
fn captures_slice_element_operations() {
    let vec_u8 = json!({"kind": "vec", "elem": int("i8")});
    for (source, op) in [
        (
            "pub fn selected(v: &mut [u8], i: usize, j: usize) { v.swap(i, j) }",
            json!({"kind": "slice", "op": {"kind": "swap", "elem": int("i8")}}),
        ),
        (
            "pub fn selected(v: &mut [Vec<u8>], i: usize, j: usize) { v.swap(i, j) }",
            json!({"kind": "slice", "op": {"kind": "swap", "elem": vec_u8}}),
        ),
        (
            "pub fn selected(v: &mut [Vec<u8>]) { v.reverse() }",
            json!({"kind": "slice", "op": {"kind": "reverse", "elem": vec_u8}}),
        ),
        (
            "pub fn selected(v: &[u32], x: &u32) -> Result<usize, usize> { v.binary_search(x) }",
            json!({"kind": "slice", "op": {"kind": "binary_search", "width": "i32", "signed": false}}),
        ),
        (
            "pub fn selected(v: &mut [Vec<u8>], i: usize) -> (&mut [Vec<u8>], &mut [Vec<u8>]) {\n\
                 v.split_at_mut(i)\n\
             }",
            json!({"kind": "slice_split_at", "mutability": "mut", "elem": vec_u8}),
        ),
        (
            "pub unsafe fn selected(v: &mut [u8], i: usize) -> &mut u8 {\n\
                 unsafe { v.get_unchecked_mut(i) }\n\
             }",
            json!({"kind": "slice_get_unchecked_index"}),
        ),
        (
            "pub unsafe fn selected(t: &[[u8; 4]], i: usize) -> &[u8; 4] {\n\
                 unsafe { t.get_unchecked(i) }\n\
             }",
            json!({"kind": "slice_get_unchecked_index"}),
        ),
    ] {
        assert_eq!(selected_core_calls(source), [op], "{source}");
    }
}

/// The private word reversal requires eight-byte pointers. Profile v2
/// captures this call with the target-sized slice operation on both ABIs.
#[test]
fn reverses_words_at_the_target_pointer_width() {
    for target in ["i686-unknown-linux-gnu", "x86_64-unknown-linux-gnu"] {
        let input = captured_for(target, "pub fn edit(v: &mut [usize]) { v.reverse() }");
        let ops = core_calls(&input.manifest());
        assert_eq!(
            ops,
            [json!({"kind": "slice", "op": {
                "kind": "reverse", "elem": int("isize")
            }})]
        );
    }
}

/// With 32-bit pointers the same functions make the same calls, and capture
/// compares the layout of `Result<usize, usize>` with rustc's.
#[test]
fn captures_slice_operations_for_a_target_with_32_bit_pointers() {
    let source = "pub fn edit(v: &mut [u16], i: usize, j: usize) { v.swap(i, j); v.reverse() }\n\
        pub fn find(v: &[u16], x: &u16) -> Result<usize, usize> { v.binary_search(x) }\n\
        pub unsafe fn row(t: &[[u16; 4]], i: usize) -> &[u16; 4] {\n\
            unsafe { t.get_unchecked(i) }\n\
        }";
    let arm = captured_for("armv7-unknown-linux-gnueabihf", source);
    let x86 = captured_for("x86_64-unknown-linux-gnu", source);
    let calls = core_calls(&arm.manifest());
    assert_eq!(calls, core_calls(&x86.manifest()));
    let kinds: Vec<_> = calls.iter().map(|op| op["op"]["kind"].as_str()).collect();
    assert_eq!(kinds, [Some("swap"), Some("reverse"), Some("binary_search"), None]);
    compile_captured_lean_if_trusted_sources_present(&arm.output.join("Captured.lean"));
}

/// `core` defines `^=` with a reference on its right by the `^=` of integers.
/// Capture runs that body, so it needs no contract.
#[test]
fn captures_xor_assign_with_a_reference_without_a_contract() {
    let fixture = Capture::new(b"pub fn selected(d: &mut [u8], s: &[u8]) { d[0] ^= &s[0]; }");
    let out = fixture.selected_command().arg("--panic=abort").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fixture.manifest();
    assert!(core_calls(&manifest).is_empty(), "{manifest}");
    let blocks = manifest["program"]["bodies"][0]["blocks"].to_string();
    assert!(blocks.contains(r#""op":"bit_xor""#), "{blocks}");
}

#[test]
fn refuses_unmodeled_slice_operations() {
    for (source, needle) in [
        (
            "pub fn selected(v: &[char], x: &char) -> Result<usize, usize> { v.binary_search(x) }",
            "not an integer",
        ),
        (
            "pub unsafe fn selected(v: &mut [u8], a: usize, b: usize) -> &mut [u8] {\n\
                 unsafe { v.get_unchecked_mut(a..b) }\n\
             }",
            "index type",
        ),
        (
            "pub fn selected(v: &mut [u8], n: usize) { v.rotate_left(n) }",
            "unsupported core/alloc call `core::slice::<impl [T]>::rotate_left`",
        ),
    ] {
        assert_selected_refused(source, needle);
    }
}

/// Indexing a `&mut` slice of `Vec`s reads its length through a
/// `*const [Vec<u8>]`. No other use of a raw pointer to a `Vec` captures, since
/// the layout of `Vec` is not the one in the model.
#[test]
fn raw_pointers_to_owned_data_only_serve_bounds_checks() {
    for source in [
        "pub fn selected(v: &[Vec<u8>], i: usize) -> &Vec<u8> { &v[i] }",
        "pub fn selected(v: &mut [Vec<u8>], i: usize) -> &mut Vec<u8> { &mut v[i] }",
    ] {
        assert_eq!(selected_core_calls(source), [] as [Value; 0], "{source}");
    }
    let owned = "a raw pointer to data that owns heap buffers, is unsupported";
    let outside = "outside the Profile v2 type fragment";
    for (source, needle) in [
        ("pub fn selected(v: &[Vec<u8>]) -> *const [Vec<u8>] { v }", owned),
        ("pub fn selected(v: *const [Vec<u8>]) -> usize { v.len() }", owned),
        ("pub fn selected(v: *const [Vec<u8>]) -> *const usize { v as *const usize }", owned),
        ("pub unsafe fn selected(v: *const [Vec<u8>]) -> usize { unsafe { (&*v).len() } }", owned),
        ("pub fn selected(v: &mut [Vec<u8>]) -> *mut [Vec<u8>] { v }", owned),
        ("pub fn selected(v: *const Vec<u8>) -> *const usize { v as *const usize }", outside),
    ] {
        assert_selected_refused(source, needle);
    }
}

/// If a bounds check is dead code, `rustc` leaves only the local of its
/// `*const [Vec<u8>]`. The local has type `()` then, so no mode refuses it.
#[test]
fn a_dead_bounds_check_refuses_no_body() {
    let source = "pub fn selected(v: &mut [Vec<u8>], i: usize) -> usize { return 0; v[i].len() }";
    for mode in [&[][..], &["--experimental-tree-borrows"], &["--concurrent"]] {
        let fixture = Capture::new(source.as_bytes());
        let out = fixture.selected_command().args(mode).output().unwrap();
        assert!(out.status.success(), "{mode:?}: {}\n{}", stdout(&out), stderr(&out));
        assert!(!fixture.lean_source().contains("MirTy.rawPtr"), "{mode:?}");
    }
}

/// Tree Borrows admits these uses of `*const [Range<usize>]`. The default
/// mode reserves the pointer for a bounds check in a borrowed page body.
/// Even a length temporary is outside the fragment here.
#[test]
fn raw_pointers_to_ranges_are_locals_only_under_tree_borrows() {
    for source in [
        "pub fn selected(v: &mut [Range<usize>], i: usize) { v[i].start = 3 }",
        "pub fn selected(v: &[Range<usize>]) -> *const [Range<usize>] { v }",
        "pub fn selected(v: *const [Range<usize>]) -> Option<*const [Range<usize>]> { Some(v) }",
        "pub unsafe fn selected(v: *const [Range<usize>]) -> usize { unsafe { (&*v).len() } }",
    ] {
        let source = format!("use std::ops::Range;\n{source}\n");
        let fixture = Capture::new(source.as_bytes());
        let out = fixture.selected_command().arg("--experimental-tree-borrows").output().unwrap();
        assert!(out.status.success(), "{source}: {out:?}");
        assert_selected_refused(&source, "outside the Profile v2 type fragment");
    }
}
