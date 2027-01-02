// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `Vec::as_ptr` and `Vec::as_mut_ptr`, which only
//! `--experimental-tree-borrows` captures.

use anneal_testkit::captured_lean::elaborate_with_captured_lean;

use crate::common::*;

const TREE_BORROWS: &str = "--experimental-tree-borrows";

/// Two slices of a vector at once, and a read through `as_ptr`.
const SLAB: &str = r#"
pub struct Slab { pub data: Vec<u8>, pub size: usize }

impl Slab {
    pub fn pair_mut(&mut self, i: usize, j: usize) -> (&mut [u8], &[u8]) {
        assert_ne!(i, j);
        let n = self.size;
        assert!(i * n + n <= self.data.len() && j * n + n <= self.data.len());
        let p = self.data.as_mut_ptr();
        unsafe {
            (core::slice::from_raw_parts_mut(p.add(i * n), n),
             core::slice::from_raw_parts(p.add(j * n), n))
        }
    }
}

pub unsafe fn first(v: &Vec<u16>) -> u16 { unsafe { *v.as_ptr() } }
"#;

#[test]
fn tree_borrows_captures_the_buffer_pointer_of_a_vec() {
    let (manifest, lean) = captured(SLAB, &[TREE_BORROWS, "--panic=abort", "--overflow-checks"]);
    for (name, mutability, width) in [("Slab::pair_mut", "mut", "i8"), ("first", "shared", "i16")] {
        let blocks = body(&manifest, name)["blocks"].as_array().unwrap();
        let ops: Vec<_> = blocks
            .iter()
            .map(|b| &b["terminator"]["op"])
            .filter(|op| op["kind"] == "vec_as_ptr")
            .collect();
        let elem = serde_json::json!({ "kind": "int", "width": width, "signed": false });
        assert_eq!(ops.len(), 1, "{name}");
        assert_eq!(ops[0]["mutability"], mutability, "{name}");
        assert_eq!(ops[0]["elem"], elem, "{name}");
        let op = format!(
            "CoreCallOp.vecAsPtr Trusted.MirAst.Mutability.{mutability} \
             (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.{width} false)"
        );
        assert!(lean.contains(&op), "{op}: {lean}");
    }
}

/// The other modes do not track which pointer a buffer may be accessed with.
#[test]
fn other_modes_refuse_the_buffer_pointer_of_a_vec() {
    let source = r#"
        pub fn shared(v: &Vec<u8>) { v.as_ptr(); }
        pub fn unique(v: &mut Vec<u8>) { v.as_mut_ptr(); }
    "#;
    let reasons = refused(source, &["--report-unsupported"]);
    for method in ["as_ptr", "as_mut_ptr"] {
        let reason = format!(
            "`alloc::vec::Vec::<T, A>::{method}` requires experimental Profile v3 Tree Borrows"
        );
        assert!(reasons.contains(&reason), "{method}: {reasons}");
    }
}

/// The pointer in a `Vec` without a buffer can lead into memory that belongs to
/// something else. A claim leaves out a caller with such a `Vec`, because the
/// one with the same address and no provenance stands for it
/// (`emptyVecsPlainTb`). That is right only if no function can tell them apart.
/// Capture refuses every comparison of two pointers. If it admits one, the
/// model must give the same result for both callers.
#[test]
fn tree_borrows_refuses_to_compare_raw_pointers() {
    let source = r#"
pub fn equal(v: &Vec<u8>, p: *const u8) -> bool { v.as_ptr() == p }
pub fn differs(v: &Vec<u8>, p: *const u8) -> bool { v.as_ptr() != p }
pub fn below(v: &Vec<u8>, p: *const u8) -> bool { v.as_ptr() < p }
pub fn order(v: &Vec<u8>, p: *const u8) -> std::cmp::Ordering { v.as_ptr().cmp(&p) }
pub fn same(v: &Vec<u8>, x: &u8) -> bool { std::ptr::eq(v.as_ptr(), x) }
pub fn distance(v: &Vec<u8>, p: *const u8) -> isize { unsafe { v.as_ptr().offset_from(p) } }
"#;
    let reasons = [
        ("equal", "invalid comparison operand or destination types for Eq: (RawPtr "),
        ("differs", "invalid comparison operand or destination types for Ne: (RawPtr "),
        ("below", "invalid comparison operand or destination types for Lt: (RawPtr "),
        ("order", "<impl std::cmp::Ord for *const T>::cmp` is unsupported"),
        ("same", "unsupported core/alloc call `core::ptr::eq`"),
        ("distance", "core::ptr::const_ptr::<impl *const T>::offset_from`"),
    ];
    each_refused(source, &[TREE_BORROWS], &reasons);
}

/// A raw pointer next to a handle can reach the handle and change it. The model
/// checks the handles that a run leaves to its caller, but it retags the
/// pointer of a `Box` like a reference, so a `Box` stays apart.
#[test]
fn tree_borrows_refuses_raw_pointers_next_to_a_box() {
    for source in [
        "pub fn f(b: Box<u8>, p: *const u8) -> (u8, *const u8) { (*b, p) }",
        "pub fn f(b: &Vec<Box<u8>>, p: *const u8) -> (usize, *const u8) { (b.len(), p) }",
        "pub struct S { pub b: Box<u8>, pub v: Vec<u8> }
         pub fn f(s: &mut S) { s.v.as_mut_ptr(); }",
    ] {
        let reasons = refused(source, &[TREE_BORROWS]);
        assert!(reasons.contains("body mixes Box and raw-pointer locals"), "{source}: {reasons}");
    }
}

/// A type of the library that owns a `Vec` promises more about it than the end
/// of a run checks. The model has such types for a struct with a private `Vec`.
#[test]
fn tree_borrows_refuses_raw_pointers_next_to_library_types_with_a_vec() {
    for source in [
        "use std::{collections::VecDeque, ops::Range};
         pub fn f(q: &VecDeque<(Range<usize>, Range<usize>)>, p: *const u8) -> (usize, *const u8) {
             (q.len(), p)
         }",
        "pub fn f(v: Vec<core::ops::Range<usize>>, p: *const u8) -> (usize, *const u8) {
             let mut n = 0;
             for r in v { n += r.end }
             (n, p)
         }",
    ] {
        let reasons = refused(source, &[TREE_BORROWS, "--panic=abort"]);
        assert!(reasons.contains("body mixes Vec/Box heap-handle"), "{source}: {reasons}");
        // Without the raw pointer, capture admits the same types.
        captured(&source.replace("*const u8", "u8"), &[TREE_BORROWS, "--panic=abort"]);
    }
}

/// The model takes the elements of a `Vec` for data without cells. Safe code
/// can also free the buffer of a `Vec` in a cell through a shared reference, or
/// give it to another `Vec`.
#[test]
fn tree_borrows_refuses_raw_pointers_next_to_a_vec_with_cells() {
    for parameter in [
        "&Vec<Cell<u8>>",
        "Vec<Cell<u8>>",
        "&mut Vec<UnsafeCell<u8>>",
        "&Vec<(u8, Cell<u8>)>",
        "&Vec<Vec<Cell<u8>>>",
        "Option<Vec<Cell<u8>>>",
        "&[Vec<Cell<u8>>]",
        "(Vec<Cell<u8>>, u8)",
        "&Cell<Vec<u8>>",
        "&UnsafeCell<Vec<u8>>",
        "&Inner",
    ] {
        let source = format!(
            "use core::cell::{{Cell, UnsafeCell}};
             pub struct Inner {{ pub count: Cell<usize>, pub data: Cell<Vec<u8>> }}
             pub fn f(_: {parameter}, p: *const u8) -> *const u8 {{ p }}"
        );
        let reasons = refused(&source, &[TREE_BORROWS]);
        let reason = "body mixes raw-pointer locals and a Vec with an UnsafeCell";
        assert!(reasons.contains(reason), "{parameter}: {reasons}");
    }
    // A cell next to a `Vec` does no harm.
    let source = "use core::cell::Cell;
        pub struct S { pub count: Cell<usize>, pub data: Vec<u8> }
        pub fn f(_: &S, _: &[Cell<u8>], p: *const u8) -> *const u8 { p }";
    captured(source, &[TREE_BORROWS]);
}

/// Capture looks into every field of a type with a cell, even one that the
/// function does not use. So it refuses each library type there that the model
/// does not have. It knows `VecDeque`, but only with the elements of the model.
#[test]
fn tree_borrows_refuses_unknown_owners_next_to_a_cell() {
    for (field, reason) in [
        (
            "RefCell<BinaryHeap<u8>>",
            "unsupported type: std::cell::RefCell<std::collections::BinaryHeap<u8,",
        ),
        ("Cell<Held>", "unsupported deque element or layout: std::collections::VecDeque<u8,"),
        ("Rc<Inner>", "unsupported type: std::rc::Rc<"),
    ] {
        let source = format!(
            "use std::{{cell::{{Cell, RefCell}}, collections::{{BinaryHeap, VecDeque}}, rc::Rc}};
             pub struct Inner {{ data: Cell<Vec<u8>> }}
             pub struct Held {{ id: u32, data: VecDeque<u8> }}
             pub struct S {{ count: Cell<usize>, data: {field} }}
             fn add_one(count: &Cell<usize>) {{
                 let p = count.as_ptr();
                 unsafe {{ *p += 1 }}
             }}
             pub fn f(s: &S) {{ add_one(&s.count) }}"
        );
        let reasons = refused(&source, &[TREE_BORROWS]);
        assert!(reasons.contains(reason), "{field}: {reasons}");
    }
}

/// A raw pointer to one field can reach the others. So capture must refuse each
/// library type whose fields in the model are not those that it has in memory.
#[test]
fn tree_borrows_refuses_types_with_other_fields_than_in_memory() {
    for ty in [
        "BTreeSet<u8>",
        "vec::IntoIter<u8>",
        "vec::Drain<'static, u8>",
        "array::IntoIter<u8, 4>",
        "slice::Iter<'static, u8>",
        "slice::IterMut<'static, u8>",
        "slice::ChunksExact<'static, u8>",
        "Enumerate<slice::Iter<'static, u8>>",
        "Zip<slice::Iter<'static, u8>, slice::Iter<'static, u8>>",
    ] {
        // `by_call` reaches the first field through a function that does not
        // name its type.
        let source = format!(
            r"use std::{{array, collections::BTreeSet, iter::{{Enumerate, Zip}}, slice, vec}};
pub fn direct(s: &({ty}, u8)) -> *const u8 {{ &raw const s.1 }}
pub fn by_call(s: &({ty}, u8)) -> usize {{ word_before(&s.1) }}
fn word_before(x: &u8) -> usize {{
    unsafe {{ (x as *const u8).wrapping_sub(8).cast::<usize>().read_unaligned() }}
}}"
        );
        let name = ty.split('<').next().unwrap();
        each_refused(&source, &[TREE_BORROWS], &[("direct", name), ("by_call", name)]);
    }
}

/// A body without raw pointers can call one that has some. Then the end of its
/// run needs to know that it has such a `Vec` (`TbTypeMeta.cellVecs`).
#[test]
fn tree_borrows_records_a_vec_with_cells() {
    let source = r#"
        use core::cell::Cell;
        pub fn cells(v: &Vec<Cell<u8>>) -> usize { v.len() }
        pub fn in_cell(v: &mut Cell<Vec<u8>>) -> usize { v.get_mut().len() }
        pub fn plain(v: &Vec<u8>, c: &Cell<u8>) -> usize { c.set(1); v.len() }
        pub fn next_to_box(v: &Vec<Cell<u8>>, b: &Box<u8>) -> usize { v.len() + **b as usize }
    "#;
    let (manifest, lean) = captured(source, &[TREE_BORROWS]);
    // A `Box` rules out raw pointers in the whole run.
    for (name, recorded) in
        [("cells", true), ("in_cell", true), ("plain", false), ("next_to_box", false)]
    {
        let flag = body(&manifest, name).get("tb_cell_vecs");
        assert_eq!(flag.is_some_and(|flag| flag == true), recorded, "{name}");
        assert_eq!(flag.is_some(), recorded, "{name}");
    }
    // For each of the two bodies, once in the body and once in `tbProgramMeta`.
    assert_eq!(lean.matches("cellVecs := true }").count(), 4, "{lean}");
}

/// Capture does not say that a function has a `Vec` with cells if the function
/// also has an owner that rules out raw pointers (`Ty::has_box_tb`). So the
/// model must know each of these owners, too, in
/// `Trusted.MirSemantics.tyHasBoxTb`. Otherwise it would let a run of the
/// function use raw pointers.
#[test]
fn capture_and_the_model_agree_on_owners_that_rule_out_raw_pointers() {
    let mut source = "
        use std::{arch::x86_64::__m128i, borrow::Cow, cell::Cell, cmp::Ordering};
        use std::{collections::VecDeque, num::NonZeroU8, ops::{Range, RangeInclusive}};
        use std::mem::{ManuallyDrop, MaybeUninit};
        pub struct Plain { a: u8, b: u32 }
        pub struct Named { name: String, v: Vec<u8> }
        pub struct Slab { data: Vec<u8>, map: Option<Vec<usize>> }
        pub enum Kind { A, B }
        pub enum Data { A(u8), B { x: u32, y: u64 } }
        pub enum Choice { Empty, Full(Box<u8>) }
        pub enum Holds { Empty, Full(Vec<u8>) }
        pub union Bits { a: u32, b: [u8; 4] }
        type Ranges = (Range<usize>, Range<usize>);
    "
    .to_owned();
    #[rustfmt::skip]
    let closed = [
        "Box<u8>", "&Box<[u8]>", "&Box<Vec<u8>>", "&Box<Plain>", "&&Box<u8>", "&[Box<u8>; 2]",
        "&(Box<u8>, u8)", "&Option<Box<u8>>", "&Result<Box<u8>, u8>", "&Cell<Box<u8>>", "&Choice",
        "Vec<Box<u8>>", "&Vec<Vec<Box<u8>>>", "String", "&mut String", "&[String]", "&Vec<String>",
        "&Option<String>", "&Named", "&Vec<Named>", "&VecDeque<Ranges>", "&Cow<'_, [u8]>",
        "&Vec<Cow<'_, [u8]>>", "&Vec<(&[u8], &[u8])>",
    ];
    #[rustfmt::skip]
    let open = [
        "u8", "&str", "&[u8]", "&Cell<u8>", "Vec<u8>", "&mut Vec<u8>", "&&Vec<u8>", "&[Vec<u8>]",
        "&[Vec<u8>; 2]", "&(Vec<u8>, u8)", "&Option<Vec<usize>>", "&Cell<Vec<u8>>", "&Slab",
        "&Holds", "&Vec<Vec<u8>>", "&Vec<Option<Vec<u8>>>", "&Vec<Slab>", "&Vec<Holds>",
        "&Vec<Cell<u8>>", "&Vec<()>", "&Vec<bool>", "&Vec<char>", "&Vec<f32>", "&Vec<i128>",
        "&Vec<NonZeroU8>", "&Vec<Ordering>", "&Vec<__m128i>", "&Vec<fn(u8) -> u8>", "&Vec<[u8; 4]>",
        "&Vec<(u8, u32)>", "&Vec<Plain>", "&Vec<Kind>", "&Vec<Data>", "&Vec<Option<u8>>",
        "&Vec<Option<NonZeroU8>>", "&Vec<Result<u8, u16>>", "&Vec<Range<usize>>", "&Vec<Range<u8>>",
        "&Vec<RangeInclusive<usize>>", "&Vec<Bits>", "&Vec<MaybeUninit<u8>>",
        "&Vec<ManuallyDrop<u8>>",
    ];
    for (i, ty) in closed.iter().chain(&open).enumerate() {
        source += &format!("pub fn f{i}(_: &Vec<Cell<u8>>, _: {ty}) {{}}\n");
    }
    let fixture = Capture::new(source.as_bytes());
    // `Check.lean` below can import only a capture that is one file.
    let args = ["--scope=crate", TREE_BORROWS, "--shard-min-bodies=100"];
    let out = fixture.command().args(args).output().unwrap();
    assert!(out.status.success(), "{}", stdout(&out));
    let manifest = fixture.manifest();
    for (i, ty) in closed.iter().chain(&open).enumerate() {
        let marked = body(&manifest, &format!("f{i}")).get("tb_cell_vecs").is_some();
        assert_eq!(marked, i >= closed.len(), "{ty}");
    }
    let check = "import Trusted.MirSemantics.State\n\
        import Captured\n\
        open Trusted.MirAst Trusted.MirSemantics\n\
        attribute [local instance] lp64Layout\n\
        example : Captured.program.bodies.all (fun body =>\n\
            body.tbMeta.cellVecs != body.locals.any tyHasBoxTb) = true := by decide +kernel\n";
    let lean = fixture.output.join("Captured.lean");
    if compile_captured_lean_if_trusted_sources_present(&lean) {
        elaborate_with_captured_lean(&lean, &["Trusted/MirSemantics/State"], check);
    }
}
