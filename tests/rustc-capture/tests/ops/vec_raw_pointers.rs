// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `Vec::as_ptr` and `Vec::as_mut_ptr`, which only
//! `--experimental-tree-borrows` captures.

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
    "#;
    let (manifest, lean) = captured(source, &[TREE_BORROWS]);
    for (name, recorded) in [("cells", true), ("in_cell", true), ("plain", false)] {
        let flag = body(&manifest, name).get("tb_cell_vecs");
        assert_eq!(flag.is_some_and(|flag| flag == true), recorded, "{name}");
        assert_eq!(flag.is_some(), recorded, "{name}");
    }
    // For each of the two bodies, once in the body and once in `tbProgramMeta`.
    assert_eq!(lean.matches("cellVecs := true }").count(), 4, "{lean}");
}
