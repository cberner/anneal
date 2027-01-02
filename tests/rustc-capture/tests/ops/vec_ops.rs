// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Operations that clone, move, or drop the elements of a `Vec`
//! (`Trusted.MirSemantics.VecContracts`).

use serde_json::{Value, json};

use crate::{common::*, targets::captured_for};

fn int(width: &str) -> Value {
    json!({"kind": "int", "width": width, "signed": false})
}

fn vec_of(elem: Value) -> Value {
    json!({"kind": "vec", "elem": elem})
}

#[test]
fn captures_vec_element_operations() {
    let (u8_ty, vec_u8) = (int("i8"), vec_of(int("i8")));
    for (source, op) in [
        (
            "pub fn selected(n: usize) -> Vec<u8> { vec![0; n] }",
            json!({"kind": "from_elem", "elem": u8_ty, "copies": true, "zeroes": true}),
        ),
        (
            "pub fn selected(x: Vec<u8>, n: usize) -> Vec<Vec<u8>> { vec![x; n] }",
            json!({"kind": "from_elem", "elem": vec_u8, "copies": true, "zeroes": false}),
        ),
        (
            "pub fn selected(s: &[u8]) -> Vec<u8> { s.to_vec() }",
            json!({"kind": "from_slice", "elem": u8_ty, "copies": true}),
        ),
        (
            "pub fn selected(s: &[u8]) -> Vec<u8> { Vec::from(s) }",
            json!({"kind": "from_slice", "elem": u8_ty, "copies": true}),
        ),
        ("pub fn selected(v: &Vec<u8>) -> bool { v.is_empty() }", json!({"kind": "is_empty"})),
        ("pub fn selected(v: &mut Vec<u8>) { v.clear() }", json!({"kind": "clear"})),
        (
            "pub fn selected(v: &mut Vec<Vec<u8>>, n: usize) { v.truncate(n) }",
            json!({"kind": "truncate"}),
        ),
        (
            "pub fn selected(v: &mut Vec<u8>, i: usize) { v.insert(i, 0) }",
            json!({"kind": "insert"}),
        ),
        (
            "pub fn selected(v: &mut Vec<Vec<u8>>, i: usize) -> Vec<u8> { v.remove(i) }",
            json!({"kind": "remove"}),
        ),
        (
            "pub fn selected(v: &mut Vec<Vec<u8>>, i: usize) -> Vec<u8> { v.swap_remove(i) }",
            json!({"kind": "swap_remove"}),
        ),
        (
            "pub fn selected(v: &mut Vec<u8>, w: &Vec<u8>) { v.extend(w) }",
            json!({"kind": "extend_vec"}),
        ),
        ("pub fn selected(v: &mut Vec<u8>) -> Option<u8> { v.pop() }", json!({"kind": "pop"})),
        (
            "pub struct S { pub a: u8, pub v: Vec<u8> }\n\
             pub fn selected(v: &mut Vec<S>) -> Option<S> { v.pop() }",
            json!({"kind": "pop"}),
        ),
        (
            "pub fn selected(v: &mut Vec<u8>) -> Vec<u8> { core::mem::take(v) }",
            json!({"kind": "mem_take", "ty": vec_u8}),
        ),
        (
            "pub fn selected(v: &mut usize) -> usize { core::mem::take(v) }",
            json!({"kind": "mem_take", "ty": int("isize")}),
        ),
        (
            "pub fn selected(v: &mut Option<Vec<u8>>) -> Option<Vec<u8>> { core::mem::take(v) }",
            json!({"kind": "mem_take", "ty": {"kind": "option", "elem": vec_u8}}),
        ),
    ] {
        let ops = selected_core_calls(source);
        assert_eq!(ops, [json!({"kind": "vec", "op": op})], "{source}");
    }
}

/// Every range over `usize` indexes a `Vec`. `a..=b` is built by a call of its
/// own.
#[test]
fn captures_vec_indexing_by_a_range() {
    for (range, extra) in [
        ("a..b", 0),
        ("a..", 0),
        ("..b", 0),
        ("..", 0),
        ("..=b", 0),
        ("a..=b", 1),
        ("core::ops::Range { start: a, end: b }", 0),
    ] {
        for (reference, mutability) in [("&", "shared"), ("&mut ", "mut")] {
            let source = format!(
                "pub fn selected(v: {reference}Vec<u16>, a: usize, b: usize) -> {reference}[u16] {{\n\
                     let _ = (a, b);\n\
                     {reference}v[{range}]\n\
                 }}"
            );
            let ops = selected_core_calls(&source);
            assert_eq!(ops.len(), 1 + extra, "{source}: {ops:?}");
            let index = json!({"kind": "index_range", "mutability": mutability});
            assert_eq!(ops[extra], json!({"kind": "vec", "op": index}), "{source}");
        }
    }
    // This one has an operation of its own, which Tree Borrows has a rule for.
    let ops = selected_core_calls("pub fn selected(v: &Vec<u8>) -> &[u8] { &v[..] }");
    assert_eq!(ops, [json!({"kind": "vec_index_full"})]);
}

/// With 32-bit pointers the same functions make the same calls. Capture
/// compares the layout of every `Vec`, and of every struct that holds one, with
/// rustc's.
#[test]
fn captures_vec_operations_for_a_target_with_32_bit_pointers() {
    let source = "pub struct Held { pub a: u8, pub v: Vec<u16> }\n\
        pub fn make(x: u16, n: usize) -> Vec<u16> { vec![x; n] }\n\
        pub fn edit(v: &mut Vec<u16>, w: &Vec<u16>, i: usize) {\n\
            v.insert(i, 1);\n\
            v.extend(w);\n\
            v.truncate(i);\n\
        }\n\
        pub fn take(v: &mut Vec<Held>, i: usize) -> (Held, Held, Vec<Held>) {\n\
            (v.remove(i), v.swap_remove(i), core::mem::take(v))\n\
        }\n\
        pub fn part(v: &Vec<u16>, i: usize, j: usize) -> Vec<u16> { v[i..j].to_vec() }";
    let arm = captured_for("armv7-unknown-linux-gnueabihf", source);
    let kinds = |fixture: &Capture| -> Vec<Value> {
        core_calls(&fixture.manifest()).iter().map(|op| op["op"]["kind"].clone()).collect()
    };
    let x86 = captured_for("x86_64-unknown-linux-gnu", source);
    assert_eq!(kinds(&arm), kinds(&x86));
    let expected = ["from_elem", "insert", "extend_vec", "truncate", "remove", "swap_remove"];
    assert_eq!(kinds(&arm), [&expected[..], &["mem_take", "index_range", "from_slice"]].concat());
    // `Held`: size, alignment as a power of two, and field offsets.
    assert!(arm.lean_source().contains(" 16 2 [12, 0])"), "{}", arm.lean_source());
    compile_captured_lean_if_trusted_sources_present(&arm.output.join("Captured.lean"));
}

/// `extend` from a slice does what `extend_from_slice` does.
#[test]
fn captures_vec_extend_from_a_slice() {
    let source = "pub fn selected(v: &mut Vec<u8>, s: &[u8]) { v.extend(s) }";
    assert_eq!(selected_core_calls(source), [json!({"kind": "vec_extend_from_slice"})]);
    // The bytes are copied, which only a `TrivialClone` element allows.
    for source in ["&[S]", "&Vec<S>"] {
        assert_selected_refused(
            &format!(
                "#[derive(Copy)]\n\
                 pub struct S(u8);\n\
                 impl Clone for S {{ fn clone(&self) -> S {{ S(1) }} }}\n\
                 pub fn selected(v: &mut Vec<S>, s: {source}) {{ v.extend(s) }}"
            ),
            "TrivialClone",
        );
    }
}

#[test]
fn captures_structural_clones_of_vec_and_box() {
    for (ty, captured) in [
        ("Vec<u8>", vec_of(int("i8"))),
        ("Vec<Vec<u16>>", vec_of(vec_of(int("i16")))),
        ("Box<Vec<usize>>", json!({"kind": "box", "pointee": vec_of(int("isize"))})),
        ("Vec<Box<u8>>", vec_of(json!({"kind": "box", "pointee": int("i8")}))),
    ] {
        let source = format!("pub fn selected(v: &{ty}) -> {ty} {{ v.clone() }}");
        let clone = json!({"kind": "clone", "ty": captured, "copies": true});
        assert_eq!(
            selected_core_calls(&source),
            [json!({"kind": "structural", "op": clone})],
            "{source}"
        );
    }
}

/// The types of the elements in the next two tests.
const ELEMENTS: &str = "#[derive(Clone, Copy)]\n\
    pub struct Copied { pub a: u32, pub b: u8 }\n\
    #[derive(Clone)]\n\
    pub struct OneByOne { pub a: u32, pub b: u8 }\n\
    #[derive(Clone, Copy)]\n\
    pub struct Generic<T> { pub a: T, pub b: u8 }\n\
    #[derive(Clone)]\n\
    pub struct Marker;\n";

/// `alloc` copies the bytes of the elements of a buffer, padding included, if
/// they are `TrivialClone`. Scalars always are, and elements that own heap
/// memory never are, so the operation is about the others.
#[test]
fn captures_whether_a_clone_copies_the_bytes_of_the_elements() {
    let clone = |ty: &str| format!("pub fn selected(v: &{ty}) -> {ty} {{ v.clone() }}");
    let to_vec =
        |elem: &str| format!("pub fn selected(s: &[{elem}]) -> Vec<{elem}> {{ s.to_vec() }}");
    let from_elem =
        |elem: &str| format!("pub fn selected(x: {elem}) -> Vec<{elem}> {{ vec![x; 2] }}");
    for (body, copies) in [
        (clone("Vec<Copied>"), true),
        (clone("Vec<(u32, u8)>"), true),
        (clone("Vec<Option<u32>>"), true),
        (clone("Vec<[Copied; 2]>"), true),
        (clone("Vec<OneByOne>"), false),
        (clone("Vec<(Copied, OneByOne)>"), false),
        // The derive of a type with a type parameter does not make it
        // `TrivialClone`, and `Result` never is.
        (clone("Vec<Generic<u32>>"), false),
        (clone("Vec<Result<u32, u8>>"), false),
        // Scalars do not count.
        (clone("Box<(Vec<f32>, Vec<OneByOne>)>"), false),
        (clone("Box<(Vec<[char; 2]>, Vec<bool>, Vec<[f64; 2]>, Vec<OneByOne>)>"), false),
        (clone("Box<(Vec<f32>, Vec<Copied>)>"), true),
        (clone("Vec<Option<OneByOne>>"), false),
        (clone("Box<(u8, OneByOne)>"), false),
        (clone("Box<[OneByOne]>"), false),
        (clone("Box<(Copied, Vec<Copied>)>"), true),
        (clone("Vec<(Vec<u8>, OneByOne)>"), true),
        (clone("Vec<(Vec<u8>, Vec<OneByOne>)>"), false),
        (to_vec("Copied"), true),
        (to_vec("OneByOne"), false),
        (to_vec("Vec<Copied>"), true),
        (to_vec("Vec<OneByOne>"), false),
        // The elements of `vec![x; n]` are clones, but not of a buffer.
        (from_elem("OneByOne"), true),
        (from_elem("Vec<Copied>"), true),
        (from_elem("Vec<OneByOne>"), false),
    ] {
        let ops = selected_core_calls(&format!("{ELEMENTS}{body}"));
        let [op] = ops.as_slice() else { panic!("{body}: {ops:?}") };
        assert_eq!(op["op"]["copies"], copies, "{body}");
    }
    // The model has one answer for all buffers in a value.
    for ty in ["Vec<(Vec<Copied>, Box<OneByOne>)>", "Box<(Vec<OneByOne>, Vec<(u32, u8)>)>"] {
        assert_selected_refused(
            &format!("{ELEMENTS}{}", clone(ty)),
            "the library clones some elements by copying their bytes and others one by one",
        );
    }
}

/// `vec![x; n]` fills its buffer with zero bytes if `alloc` can tell that `x`
/// is zero, which it does not try for every type.
#[test]
fn captures_whether_vec_from_elem_zeroes_its_buffer() {
    for (elem, zeroes) in [
        ("char", true),
        ("()", true),
        ("(u32, u8)", true),
        ("((u32, u8), bool)", true),
        ("(u8, u8, u8, u8, u8, u8, u8, u32)", true),
        ("(u8, u8, u8, u8, u8, u8, u8, u8, u32)", false),
        ("[(u32, u8); 16]", true),
        ("[(u32, u8); 17]", false),
        ("([(); 17], u32, u8)", true),
        ("([u8; 17], u32)", false),
        ("([Marker; 0], u32, u8)", true),
        ("([Marker; 1], u32, u8)", false),
        ("([[Marker; 0]; 17], u32, u8)", true),
        ("([[Marker; 1]; 2], u32, u8)", false),
        ("Option<u32>", true),
        ("(Option<u32>, u8)", true),
        ("Option<char>", false),
        ("Option<Option<u32>>", false),
        ("Option<(u32, u8)>", false),
        ("Option<Box<u32>>", true),
        ("Vec<u8>", false),
        ("Copied", false),
        ("(Copied, u8)", false),
    ] {
        let source = format!(
            "{ELEMENTS}pub fn selected(x: {elem}, n: usize) -> Vec<{elem}> {{ vec![x; n] }}"
        );
        let ops = selected_core_calls(&source);
        let [op] = ops.as_slice() else { panic!("{elem}: {ops:?}") };
        assert_eq!(op["op"]["zeroes"], zeroes, "{elem}");
    }
}

/// The model clones an element part by part and never calls a hand-written
/// `Clone`, which may do anything. `element_impls.rs` has the other functions
/// that clone, for which capture runs the library's code instead.
#[test]
fn refuses_vec_from_elem_that_runs_a_hand_written_impl() {
    let prelude = "pub struct S { pub v: Vec<u8> }\n\
                   impl Clone for S { fn clone(&self) -> S { S { v: Vec::new() } } }\n\
                   #[derive(Clone)]\n\
                   pub struct Outer { pub s: S, pub n: u8 }\n";
    for elem in ["S", "Outer", "Vec<S>", "(u8, Box<S>)", "[S; 2]"] {
        assert_selected_refused(
            &format!(
                "{prelude}pub fn selected(x: {elem}, n: usize) -> Vec<{elem}> {{ vec![x; n] }}"
            ),
            "the `Clone` impl of `S` is not derived",
        );
    }
    // An attribute does not make an impl a derived one.
    assert_selected_refused(
        "pub struct S(Vec<u8>);\n\
         #[automatically_derived]\n\
         impl Clone for S { fn clone(&self) -> S { S(Vec::new()) } }\n\
         pub fn selected(x: S, n: usize) -> Vec<S> { vec![x; n] }",
        "the `Clone` impl of `S` is not derived",
    );
    // The model does not follow a type into itself.
    assert_selected_refused(
        "#[derive(Clone)]\n\
         pub struct Tree { pub children: Vec<Tree> }\n\
         pub fn selected(x: Tree, n: usize) -> Vec<Tree> { vec![x; n] }",
        "contains itself",
    );
}

/// `clear`, `truncate`, `vec![x; 0]`, and an `insert` that panics drop
/// elements. The model would not run a hand-written `Drop` impl, which may do
/// anything, and it would drop the contents of a `ManuallyDrop`.
#[test]
fn refuses_vec_operations_that_drop_elements_with_unmodeled_glue() {
    let prelude = "#[derive(Clone)]\n\
                   pub struct D(pub u32);\n\
                   impl Drop for D {\n\
                       fn drop(&mut self) { unsafe { core::hint::unreachable_unchecked() } }\n\
                   }\n\
                   #[derive(Clone)]\n\
                   pub struct Outer { pub n: u8, pub d: D }\n";
    let refused = |item: &str| {
        assert_selected_refused(&format!("{prelude}{item}"), "may drop a value of type");
    };
    for elem in
        ["Outer", "Option<D>", "Vec<D>", "Box<D>", "(u8, D)", "core::mem::ManuallyDrop<Vec<u8>>"]
    {
        refused(&format!("pub fn selected(v: &mut Vec<{elem}>) {{ v.clear() }}"));
    }
    for item in [
        "pub fn selected(v: &mut Vec<D>) { v.clear() }",
        "pub fn selected(v: &mut Vec<D>, n: usize) { v.truncate(n) }",
        "pub fn selected(v: &mut Vec<D>, i: usize, d: D) { v.insert(i, d) }",
        "pub fn selected(d: D) -> Vec<D> { vec![d; 0] }",
    ] {
        refused(item);
    }
    // These move an element out and drop nothing.
    for (item, op) in [
        ("pub fn selected(v: &mut Vec<D>) -> Option<D> { v.pop() }", "pop"),
        ("pub fn selected(v: &mut Vec<D>, i: usize) -> D { v.remove(i) }", "remove"),
        ("pub fn selected(v: &mut Vec<D>, i: usize) -> D { v.swap_remove(i) }", "swap_remove"),
    ] {
        let expected = json!({"kind": "vec", "op": {"kind": op}});
        assert_eq!(selected_core_calls(&format!("{prelude}{item}")), [expected], "{op}");
    }
}

/// `push` drops its argument only if it panics because the `Vec` cannot grow.
/// For an element type whose drop glue the model does not run, an operation of
/// its own has no verdict then. The other models do not have it.
#[test]
fn captures_a_push_that_may_drop_an_element_with_unmodeled_glue() {
    let prelude = "pub struct D(pub u32);\n\
                   impl Drop for D {\n\
                       fn drop(&mut self) { unsafe { core::hint::unreachable_unchecked() } }\n\
                   }\n\
                   pub struct Plain { pub n: u8, pub v: Vec<u8> }\n";
    let push = |elem: &str, flags: &[&str]| {
        let item = format!("pub fn selected(v: &mut Vec<{elem}>, x: {elem}) {{ v.push(x) }}");
        let fixture = Capture::new(format!("{prelude}{item}").as_bytes());
        let output = fixture.selected_command().args(flags).output().unwrap();
        (fixture, output)
    };
    let drops = json!({"kind": "vec", "op": {"kind": "push_drop"}});
    let plain = json!({"kind": "vec_push"});
    for (elem, op) in [
        ("D", &drops),
        ("(u8, D)", &drops),
        ("Option<D>", &drops),
        ("Vec<D>", &drops),
        ("Plain", &plain),
        ("Vec<u8>", &plain),
        ("u8", &plain),
    ] {
        for flags in [&["--panic=abort"][..], &["--panic=unwind"]] {
            let (fixture, output) = push(elem, flags);
            assert!(output.status.success(), "{elem} {flags:?}: {}", stderr(&output));
            assert_eq!(&core_calls(&fixture.manifest())[0], op, "{elem} {flags:?}");
        }
    }
    let (fixture, output) = push("D", &["--panic=abort", "--experimental-tree-borrows"]);
    assert_refused("D", &fixture, &output, "may drop a value of type");
    let (fixture, output) = push("u8", &["--panic=abort", "--experimental-tree-borrows"]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(core_calls(&fixture.manifest()), [plain]);
}

#[test]
fn refuses_unmodeled_vec_operations() {
    for (source, needle) in [
        (
            "pub fn selected(v: &mut Box<u8>) -> Box<u8> { core::mem::take(v) }",
            "its default value is not modeled",
        ),
        (
            "#[derive(Default)]\n\
             pub struct S { pub v: Vec<u8> }\n\
             pub fn selected(v: &mut S) -> S { core::mem::take(v) }",
            "its default value is not modeled",
        ),
        (
            "pub fn selected(v: &mut Vec<u8>, i: usize) -> Vec<u8> { v.split_off(i) }",
            "unsupported core/alloc call `alloc::vec::Vec::<T, A>::split_off`",
        ),
    ] {
        assert_selected_refused(source, needle);
    }
}

/// The contracts are about buffers of the global allocator. The translation of
/// types already refuses a `Vec` with another one.
#[test]
fn refuses_vec_operations_with_another_allocator() {
    for body in ["v.clear()", "v.truncate(1)", "v.insert(0, 1)", "let _ = v.pop();"] {
        let source = format!(
            "#![feature(allocator_api)]\n\
             use core::alloc::{{AllocError, Allocator, Layout}};\n\
             use core::ptr::NonNull;\n\
             #[derive(Clone, Copy)]\n\
             pub struct Never;\n\
             unsafe impl Allocator for Never {{\n\
                 fn allocate(&self, _: Layout) -> Result<NonNull<[u8]>, AllocError> {{ Err(AllocError) }}\n\
                 unsafe fn deallocate(&self, _: NonNull<u8>, _: Layout) {{}}\n\
             }}\n\
             pub fn selected(v: &mut Vec<u8, Never>) {{ {body} }}"
        );
        let fixture = Capture::new(source.as_bytes());
        let output = fixture
            .selected_command()
            .args(["--panic=abort", "--allow-unstable-feature=allocator_api"])
            .output()
            .unwrap();
        assert_refused(body, &fixture, &output, "unsupported type: std::vec::Vec<u8, Never>");
    }
}
