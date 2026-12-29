// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Fixed arrays, rodata, slices, byte/zeroed/str core ops, and owned range
//! layouts.

use serde_json::Value;
use sha2::{Digest, Sha256};

use crate::common::*;

#[test]
fn profile_v2_captures_fixed_arrays_rodata_unsize_projected_discriminant_and_core_calls() {
    let src = b"\
        #[repr(u8)]\n\
        pub enum Tag { Alpha = 1, Beta = 2 }\n\
        const HEADER: [u8; 4] = [0x10, 0x20, 0x30, 0x40];\n\
        pub fn pack_u64_u32(hi: u64, lo: u32) -> [u8; 12] {\n\
            let [a0, a1, a2, a3, a4, a5, a6, a7] = hi.to_le_bytes();\n\
            let [b0, b1, b2, b3] = lo.to_le_bytes();\n\
            [a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3]\n\
        }\n\
        pub fn repeat_and_unsize(v: u8) -> usize {\n\
            let arr = [v; 5];\n\
            let s: &[u8] = &arr;\n\
            s.len()\n\
        }\n\
        pub unsafe fn mut_unsize(arr: &mut [u8; 3]) -> &mut [u8] {\n\
            arr\n\
        }\n\
        pub unsafe fn raw_unsize(p: *const [u8; 4]) -> *const [u8] {\n\
            p\n\
        }\n\
        pub fn rodata_slice_len() -> usize {\n\
            let s: &[u8] = &HEADER;\n\
            s.len()\n\
        }\n\
        pub fn tag_eq(a: &Tag, b: &Tag) -> bool {\n\
            match (a, b) {\n\
                (Tag::Alpha, Tag::Alpha) | (Tag::Beta, Tag::Beta) => true,\n\
                _ => false,\n\
            }\n\
        }\n\
        pub fn array_eq(a: &[u8; 4]) -> bool {\n\
            *a == HEADER\n\
        }\n\
        pub fn array_head_tail(a: [u8; 4]) -> u8 {\n\
            let [first, .., last] = a;\n\
            first + last\n\
        }\n";
    let cap = Capture::new(src);
    let out = cap
        .command()
        .args([
            "--select=pack_u64_u32",
            "--select=repeat_and_unsize",
            "--select=mut_unsize",
            "--select=raw_unsize",
            "--select=rodata_slice_len",
            "--select=tag_eq",
            "--select=array_eq",
            "--select=array_head_tail",
        ])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "Profile v2 array crate capture should succeed:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let manifest = cap.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2, "{manifest}");
    let lean = std::fs::read_to_string(cap.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("MirTy.array"), "{lean}");
    assert!(lean.contains("ProjectionElem.constantIndex"), "{lean}");
    assert!(lean.contains("Rvalue.aggregateArray"), "{lean}");
    assert!(lean.contains("Rvalue.repeat_"), "{lean}");
    assert!(lean.contains("CastKind.unsize"), "{lean}");
    assert!(lean.contains("CoreCallOp.intToLeBytes"), "{lean}");
    assert!(lean.contains("CoreCallOp.arrayEq"), "{lean}");
    assert!(lean.contains("ConstLit.rodataRef"), "{lean}");
}

#[test]
fn profile_v2_refuses_unsupported_array_and_rodata_shapes() {
    for (name, source, expected_reason) in [
        (
            "array-of-refs",
            "pub fn selected<'a>(a: [&'a u8; 2]) -> u8 { *a[0] }\n",
            "outside the Profile v2 type fragment",
        ),
        (
            "array-of-overflow-pair",
            "pub fn selected(a: [(u32, bool); 2]) -> u32 { a[0].0 }\n",
            "outside the Profile v2 type fragment",
        ),
        (
            "array-of-ref-tuple",
            "pub fn selected<'a>(a: [(&'a u8, u16); 2]) -> u8 { *a[0].0 }\n",
            "outside the Profile v2 type fragment",
        ),
        (
            "slice-pattern-from-end",
            "pub fn selected(s: &[u8]) -> u8 {\n\
                 match *s {\n\
                     [.., last] => last,\n\
                     [] => 0,\n\
                 }\n\
             }\n",
            // `match *s` mentions the unsized place `*s`, which capture checks
            // as a read like any other deref of a slice.
            "unsized deref of",
        ),
        (
            "array-of-refs-partial-eq",
            "pub fn selected<'a>(a: &[&'a u8; 2], b: &[&'a u8; 2]) -> bool { a == b }\n",
            "outside the Profile v2 type fragment",
        ),
        (
            "enum-array-custom-partial-eq",
            "#[repr(u8)] pub enum Tag { A = 0, B = 1 }\n\
             impl PartialEq for Tag { fn eq(&self, _: &Self) -> bool { true } }\n\
             pub fn selected(a: &[Tag; 2], b: &[Tag; 2]) -> bool { *a == *b }\n",
            "the `PartialEq` impl of `Tag` is not derived",
        ),
        (
            "wrapper-unsize",
            "pub struct Wrap<T: ?Sized>(pub T);\n\
             pub fn selected<'a>(w: &'a Wrap<[u8; 2]>) -> &'a Wrap<[u8]> { w }\n",
            "lacks layout",
        ),
        (
            "rodata-with-provenance",
            "const P: *const u8 = {\n\
                 const INNER: &u8 = &7u8;\n\
                 (&INNER as *const &u8).cast::<u8>()\n\
             };\n\
             pub fn selected() -> *const u8 { P }\n",
            "provenance-bearing global allocation constants are unsupported",
        ),
    ] {
        let fixture = Capture::new(source.as_bytes());
        let output = fixture.selected_command().output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        let reason = failure["unsupported"][0]["reason"].as_str().unwrap_or_default();
        assert!(
            reason.contains(expected_reason),
            "{name}: expected `{expected_reason}` in reason `{reason}` ({failure})"
        );
        fixture.assert_no_capture_artifacts();
    }
}

/// Slices of every scalar, array, and data-struct element type are admitted
/// local types, and `<[T]>::len` (which reads only the slice metadata) is
/// modeled for all of them.
#[test]
fn profile_v2_admits_scalar_slices_and_metadata_only_slice_len() {
    let admitted = Capture::new(b"pub fn selected<'a>(s: &'a [bool]) -> &'a [bool] { s }\n");
    let out = admitted.selected_command().arg("--panic=abort").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = admitted.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2, "{manifest}");
    let lean = std::fs::read_to_string(admitted.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("MirTy.slice Trusted.MirAst.MirTy.bool"), "{lean}");

    for source in [
        "pub fn selected(s: &[bool]) -> usize { s.len() }\n",
        "pub fn selected(s: &[[u8; 2]]) -> usize { s.len() }\n",
    ] {
        let fixture = Capture::new(source.as_bytes());
        let out = fixture.selected_command().arg("--panic=abort").output().unwrap();
        assert!(out.status.success(), "{source}: {}\n{}", stdout(&out), stderr(&out));
        let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
        assert!(lean.contains("CoreCallOp.sliceLen"), "{lean}");
    }
}

/// `&'static [T]` associated constants, which `rustc` returns as an indirect
/// `(data pointer, length)` pair, capture as `.rodata` slices of integers or
/// plain data structs (including empty ones, as in zlib-rs's
/// `StaticTreeDesc::EMPTY`), and the promoted zero-sized `&mut []` captures
/// as a mutable `&mut [T; 0]` over an empty `.rodata` allocation. Slices of
/// references and structs holding slice references stay refused.
#[test]
fn captures_static_slice_assoc_consts_and_promoted_empty_mut_slices() {
    let source = br#"
#[derive(Clone, Copy)]
pub struct Value { pub a: u16, pub b: u16 }
pub struct StaticTreeDesc { pub static_tree: &'static [Value], pub elems: usize }
impl StaticTreeDesc {
    pub const EMPTY: Self = Self { static_tree: &[], elems: 0 };
}
pub struct Tbl;
impl Tbl {
    pub const INTS: &'static [u16] = &[1, 2, 3];
    pub const VALS: &'static [Value] = &[Value { a: 1, b: 2 }, Value { a: 3, b: 4 }];
    pub const NONE: &'static [Value] = &[];
    pub const REFS: &'static [&'static u8] = &[&1];
}
pub fn ints() -> u16 { Tbl::INTS[2] }
pub fn vals() -> u16 { Tbl::VALS[1].b }
pub fn none() -> usize { Tbl::NONE.len() }
pub fn empty_tree() -> usize { StaticTreeDesc::EMPTY.static_tree.len() }
pub fn refs() -> u8 { *Tbl::REFS[0] }
pub fn take(s: &mut [u8]) -> usize { s.len() }
pub fn promoted_empty() -> usize { take(&mut []) }
"#;
    for (root, needle) in [
        ("ints", "(Trusted.MirAst.ConstLit.rodataRef [(Trusted.MirAst.RodataByte.init 1), "),
        ("vals", "] 1 0 (some 2))"),
        ("none", "(Trusted.MirAst.ConstLit.rodataRef [] 1 0 (some 0))"),
        (
            "promoted_empty",
            "(Trusted.MirAst.MirTy.ref Trusted.MirAst.Mutability.mut \
             (Trusted.MirAst.MirTy.array (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i8 \
             false) 0)) (Trusted.MirAst.ConstLit.rodataRef [] 0 0 none)",
        ),
    ] {
        let fixture = Capture::new(source);
        let out = fixture.command().arg(format!("--select={root}")).output().unwrap();
        assert!(out.status.success(), "{root}: {}\n{}", stdout(&out), stderr(&out));
        let lean = fixture.lean_source();
        assert!(lean.contains(needle), "{root}: {lean}");
    }
    for (root, needle) in [
        ("empty_tree", "provenance-bearing global allocation constants are unsupported"),
        ("refs", "outside the Profile v2 type fragment"),
    ] {
        let fixture = Capture::new(source);
        let out = fixture.command().arg(format!("--select={root}")).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{root}: {out:?}");
        let failure = status(&out).to_string();
        assert!(failure.contains(needle), "{root}: {failure}");
        fixture.assert_no_capture_artifacts();
    }
}

/// An array whose elements own heap buffers, such as Starnix eBPF's
/// `registers: [Type; 10]`, is owned data: it may be a struct field or a
/// local, and its elements are projected and laid out at `rustc`'s stride.
#[test]
fn profile_v2_captures_arrays_of_owned_data() {
    let src = br#"
        pub struct Node {
            pub id: u64,
            pub parent: Option<Box<Node>>,
        }

        pub struct Regs {
            pub regs: [Node; 3],
            pub bufs: [Vec<u8>; 2],
            pub pc: u32,
        }

        pub fn reg_id(r: &Regs, i: usize) -> u64 {
            r.regs[i].id
        }

        pub fn buf_len(r: &Regs) -> usize {
            r.bufs[1].len()
        }
    "#;
    let fixture = Capture::new(src);
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fixture.manifest();
    let mut structs = Vec::new();
    collect_structs(&manifest, &mut structs);
    let regs = structs
        .iter()
        .find(|s| s["fields"].as_array().is_some_and(|f| f.len() == 3 && f[0]["kind"] == "array"))
        .unwrap_or_else(|| panic!("{manifest}"));
    assert_eq!(regs["fields"][0]["elem"]["kind"], "rec_adt", "{regs}");
    assert_eq!(regs["fields"][0]["len"], 3, "{regs}");
    assert_eq!(regs["fields"][1]["elem"]["kind"], "vec", "{regs}");
}

#[test]
fn captures_bound_payloads_and_range_endpoints() {
    let src = br#"
        #![no_std]
        extern crate alloc;
        use alloc::vec::Vec;
        use core::ops::Bound;

        pub fn is_included(b: Bound<usize>) -> bool {
            matches!(b, Bound::Included(_))
        }
        pub fn unbounded() -> Bound<usize> { Bound::Unbounded }
        pub fn at(v: &Vec<u8>, i: usize) -> &u8 { &v[i] }
        pub fn part(v: &Vec<u8>, i: usize, j: usize) -> &[u8] { &v[i..j] }
        pub fn as_slices(b: &Bound<Vec<u8>>) -> Bound<&[u8]> {
            match b {
                Bound::Included(v) => Bound::Included(&v[..]),
                Bound::Excluded(v) => Bound::Excluded(&v[..]),
                Bound::Unbounded => Bound::Unbounded,
            }
        }
        pub fn as_ref(b: &Bound<Vec<u8>>) -> Bound<&Vec<u8>> { b.as_ref() }
        pub fn before_upper(bound: Bound<&[u8]>, key: &[u8]) -> bool {
            match bound {
                Bound::Included(end) => key <= end,
                Bound::Excluded(end) => key < end,
                Bound::Unbounded => true,
            }
        }

        pub fn included(i: usize) -> Bound<usize> { Bound::Included(i) }
        pub fn excluded(x: &[u8]) -> Bound<&[u8]> { Bound::Excluded(x) }
        pub fn parked(x: Vec<u8>) -> Bound<Vec<u8>> { Bound::Excluded(x) }
        pub fn lent(x: &Vec<u8>) -> Bound<&Vec<u8>> { Bound::Included(x) }
        pub fn move_bound(x: Bound<Vec<u8>>) -> Bound<Vec<u8>> {
            match x {
                Bound::Included(v) => Bound::Excluded(v),
                Bound::Excluded(v) => Bound::Included(v),
                Bound::Unbounded => Bound::Unbounded,
            }
        }
        pub fn scalar_ref(x: &Bound<usize>) -> Bound<&usize> {
            x.as_ref()
        }
        pub fn slice_ref<'a, 'b>(x: &'a Bound<&'b [u8]>) -> Bound<&'a &'b [u8]> {
            x.as_ref()
        }
        pub fn vec_ref<'a, 'b>(x: &'a Bound<&'b Vec<u8>>) -> Bound<&'a &'b Vec<u8>> {
            x.as_ref()
        }

        pub enum Position<'a> { Start, End, Before(&'a [u8]), After(&'a [u8]) }
        pub fn seek(b: Bound<&[u8]>) -> Position<'_> {
            match b {
                Bound::Included(k) => Position::Before(k),
                Bound::Excluded(k) => Position::After(k),
                Bound::Unbounded => Position::Start,
            }
        }
    "#;
    for flags in [&[][..], &["--experimental-tree-borrows"][..]] {
        let cap = Capture::new(src);
        let out =
            cap.command().args(flags).args(["--scope=crate", "--panic=abort"]).output().unwrap();
        assert!(out.status.success(), "{flags:?}: {}\n{}", stdout(&out), stderr(&out));
        let manifest = cap.manifest();
        assert_eq!(manifest["selected"].as_array().unwrap().len(), 16, "{manifest}");
        let lean = cap.lean_source();
        for (op, count) in [("boundAsRef", 4), ("vecIndexFull", 2), ("vecIndex", 1)] {
            assert_eq!(lean.matches(&format!("CoreCallOp.{op} ")).count(), count, "{op}: {lean}");
        }
        let range = if flags.is_empty() {
            "VecOp.indexRange Trusted.MirAst.Mutability.shared"
        } else {
            "CoreCallOp.vecIndexRange "
        };
        assert_eq!(lean.matches(range).count(), 1, "{range}: {lean}");
        let mut rejected = vec![
            ("pub fn selected(x: std::ops::Bound<&[u16]>) { let _ = x; }", "Bound"),
            ("pub fn selected(x: std::ops::Bound<&mut [u8]>) { let _ = x; }", "Bound"),
            (
                "use std::ops::Bound; pub fn selected(x: &Vec<u8>) -> &[u8] {
                     &x[(Bound::Excluded(1), Bound::Unbounded)]
                 }",
                "index type",
            ),
        ];
        if !flags.is_empty() {
            // Only Profile v2 supports these through VecOp::IndexRange.
            rejected.extend([
                ("pub fn selected(x: &Vec<u8>) -> &[u8] { &x[1..] }", "index type"),
                ("pub fn selected(x: &Vec<u16>) -> &[u16] { &x[..] }", "index type"),
                ("pub fn selected(x: &Vec<u16>) -> &[u16] { &x[0..1] }", "index type"),
            ]);
        }
        for (src, reason) in rejected {
            let bad = Capture::new(src.as_bytes());
            let out = bad
                .command()
                .args(flags)
                .args(["--select=selected", "--panic=abort"])
                .output()
                .unwrap();
            let fail = status(&out);
            assert_eq!(out.status.code(), Some(1), "{flags:?} {src}: {fail}");
            assert_eq!(fail["status"], "unsupported", "{fail}");
            assert!(fail["unsupported"][0]["reason"].as_str().unwrap().contains(reason), "{fail}");
            bad.assert_no_capture_artifacts();
        }
    }
}

#[test]
fn borrowed_bound_results_require_the_matching_shared_receiver() {
    let src = br#"
        use std::ops::Bound;

        pub fn one<'a, 'b>(x: &'a Bound<&'b [u8]>) -> Bound<&'a &'b [u8]> {
            x.as_ref()
        }
        pub fn two<'a, 'b>(x: &'a Bound<&'b [u8]>, _: usize) -> Bound<&'a &'b [u8]> {
            x.as_ref()
        }
        pub fn wrong<'a, 'b>(_: &'a Bound<&'b [u8]>) -> Bound<&'a &'b Vec<u8>> {
            Bound::Unbounded
        }
    "#;
    for (item, supported) in [("one", true), ("two", false), ("wrong", false)] {
        for scan in [false, true] {
            let fixture = Capture::new(src);
            let mut cmd = fixture.command();
            cmd.args(["--select", item, "--panic=abort"]);
            if scan {
                cmd.arg("--report-unsupported");
            }
            let out = cmd.output().unwrap();
            assert_eq!(out.status.success(), supported, "{item} {scan} {out:?}");
            if !supported {
                let failure = status(&out);
                assert_eq!(out.status.code(), Some(1));
                assert_eq!(failure["status"], "unsupported", "{failure}");
                let msg = failure["unsupported"][0]["reason"].as_str().unwrap();
                assert!(msg.contains("nested `&&T` reference"), "{failure}");
            } else if scan {
                assert_eq!(status(&out)["report"]["by_item"], serde_json::json!({}));
            }
            if scan || !supported {
                fixture.assert_no_capture_artifacts();
            }
        }
    }
}

#[test]
fn shared_cow_receivers_have_no_profile_v2_field_or_slot_layout() {
    let src = br#"
        use std::borrow::Cow;
        pub struct Wrapper<'a> { key: &'a Cow<'a, [u8]> }
        pub enum Key<'a> { Base, Suffix(&'a Cow<'a, [u8]>) }

        pub fn receiver(k: &Cow<'_, [u8]>) -> usize { k.len() }
        pub fn field(w: Wrapper<'_>) -> Wrapper<'_> { w }
        pub fn variant(k: Key<'_>) -> Key<'_> { k }
        pub fn nested(k: &Cow<'_, [u8]>) -> usize {
            let slot = &k;
            slot.len()
        }
    "#;
    let cap = Capture::new(src);
    let out = cap.command().arg("--select=receiver").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    for (root, expected) in [
        ("field", "outside the Profile v2 owned data fragment: Wrapper"),
        ("variant", "outside the Profile v2 owned data fragment: Key"),
        ("nested", "outside the Profile v2 type fragment"),
    ] {
        let cap = Capture::new(src);
        let out = cap.command().arg(format!("--select={root}")).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{root}: {out:?}");
        let fail = status(&out);
        assert_eq!(fail["status"], "unsupported", "{root}: {fail}");
        let reason = fail["unsupported"][0]["reason"].as_str().unwrap();
        assert!(reason.contains(expected), "{root}: {fail}");
        cap.assert_no_capture_artifacts();
    }
}

#[test]
fn instantiates_cow_conversions_with_implicit_type_parameters() {
    let src = br#"
        #![no_std]
        extern crate alloc;
        use alloc::borrow::Cow;
        use alloc::vec::Vec;

        pub fn separator<'a>(key: impl Into<Cow<'a, [u8]>>) -> Cow<'a, [u8]> {
            key.into()
        }
        pub fn owned(key: Vec<u8>) -> Cow<'static, [u8]> { separator(key) }
    "#;
    for flags in [&[][..], &["--experimental-tree-borrows"][..]] {
        let cap = Capture::new(src);
        let out = cap
            .command()
            .args(flags)
            .args(["--panic=abort", "--select=owned", "--instantiate"])
            .arg(r#"{"path":"separator","args":["&[u8]"]}"#)
            .output()
            .unwrap();
        assert!(out.status.success(), "{flags:?}: {}\n{}", stdout(&out), stderr(&out));
        let lean = cap.lean_source();
        for op in ["cowFromSlice", "cowFromVec"] {
            assert_eq!(lean.matches(&format!("CoreCallOp.{op}")).count(), 1, "{lean}");
        }

        let bad = Capture::new(src);
        let out = bad
            .command()
            .args(flags)
            .args(["--panic=abort", "--instantiate"])
            .arg(r#"{"path":"separator","args":["&[u16]"]}"#)
            .output()
            .unwrap();
        let fail = status(&out);
        assert_eq!(out.status.code(), Some(1), "{fail}");
        assert_eq!(fail["status"], "unsupported", "{fail}");
        assert!(
            fail["unsupported"][0]["reason"]
                .as_str()
                .unwrap()
                .contains("target trait or well-formedness predicates unsatisfied"),
            "{fail}"
        );
        bad.assert_no_capture_artifacts();
    }
}

#[test]
fn tb_borrows_shared_arc_records_through_their_pointer_niche() {
    let src = br#"
        #![no_std]
        extern crate alloc;
        use alloc::sync::Arc;
        #[derive(Clone, Copy)]
        pub struct Number { region: u32, index: u32, order: u8 }
        pub struct Page { bytes: Arc<[u8]>, number: Number }
        pub struct Entry { page: Page, position: usize, len: usize }
        pub struct Cursor { entry: Option<Entry>, service: Arc<usize> }
        pub fn number(c: &Cursor) -> Number {
            c.entry.as_ref().expect("positioned").page.number
        }
        pub fn position(c: &Cursor) -> usize {
            c.entry.as_ref().expect("positioned").position
        }
        pub fn direct(x: &Option<Entry>) -> usize {
            x.as_ref().expect("positioned").len
        }
    "#;
    let fixture = Capture::new(src);
    let out = fixture
        .command()
        .args(["--experimental-tree-borrows", "--panic=abort"])
        .args(["--select=position", "--select=number", "--select=direct"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let lean = fixture.lean_source();
    assert!(lean.contains("StructLayout.mk 8589934593 16 3 [0]"));
    assert_eq!(lean.matches("CoreCallOp.optionBorrow").count(), 3);
    assert_eq!(lean.matches("CoreCallOp.optionExpect").count(), 3);
    assert!(!lean.contains("CoreCallOp.arcAsBytes"));
}

#[test]
fn tb_refuses_arc_option_moves_mutable_peers_and_other_payloads() {
    let src = br#"
        use std::sync::{Arc, atomic::AtomicUsize};
        pub struct Record { bytes: Arc<[u8]>, position: usize }
        pub struct Other { bytes: Arc<[u16]>, position: usize }
        pub struct Extra { bytes: Arc<[u8]>, counter: AtomicUsize }
        pub struct Raw { bytes: Arc<[u8]>, cell: *mut u8 }
        pub struct Cursor { entry: Option<Record>, service: Arc<usize> }
        pub fn moved(x: Option<Record>) -> usize { x.expect("present").position }
        pub fn mutable(x: &mut Option<Record>) -> usize {
            x.as_mut().expect("present").position
        }
        pub fn peer(x: &Option<Record>, p: &mut u8) -> usize {
            *p = 3;
            x.as_ref().expect("present").position
        }
        pub fn other(x: &Option<Other>) -> usize {
            x.as_ref().expect("present").position
        }
        pub fn atomic(x: &Option<Extra>) -> bool { x.as_ref().is_some() }
        pub fn raw(x: &Option<Raw>) -> *mut u8 { x.as_ref().expect("present").cell }
        pub fn leak(c: &Cursor) -> &Record { c.entry.as_ref().expect("present") }
        pub fn mixed(c: &Cursor) -> usize {
            let n = c.entry.as_ref().expect("present").position;
            n + *c.service
        }
    "#;
    for name in ["moved", "mutable", "peer", "other", "atomic", "raw", "leak", "mixed"] {
        let fixture = Capture::new(src);
        let out = fixture
            .command()
            .args(["--experimental-tree-borrows", "--panic=abort", "--select", name])
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        assert_eq!(status(&out)["status"], "unsupported", "{name}: {out:?}");
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn tb_selects_or_transfers_a_single_optional_page() {
    let src = br#"
        #![no_std]
        extern crate alloc;
        use alloc::sync::Arc;
        pub struct Page { bytes: Arc<[u8]>, index: usize }
        pub fn choose<'a>(p: &'a Option<Page>, root: &'a Page) -> &'a Page {
            p.as_ref().unwrap_or(root)
        }
        pub fn descend(p: Page) -> Option<Page> { Some(p) }
        pub fn transfer(p: Option<Page>) -> Option<Page> { p }
        pub fn replace(p: Option<Page>, q: Page) -> Option<Page> { Some(q) }
        pub fn discard(p: Option<Page>) -> Option<Page> { None }
        pub fn take(p: &mut Option<Page>) -> Option<Page> { p.take() }
        pub fn split(p: Option<Page>) -> Page { p.unwrap() }
        pub fn borrow<'a>(p: &'a mut Option<Page>, root: &'a mut Page) -> &'a mut Page {
            p.as_mut().unwrap_or(root)
        }
    "#;
    let fixture = Capture::new(src);
    let out = fixture
        .command()
        .args(["--experimental-tree-borrows", "--panic=abort"])
        .args(["--select=choose", "--select=descend", "--select=transfer"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let lean = fixture.lean_source();
    assert_eq!(lean.matches("CoreCallOp.optionBorrow").count(), 1);
    assert_eq!(lean.matches("CoreCallOp.optionFallback").count(), 1);
    assert!(!lean.contains("CoreCallOp.arcCloneBytes"));

    for name in ["replace", "discard", "take", "split", "borrow"] {
        let fixture = Capture::new(src);
        let out = fixture
            .command()
            .args(["--experimental-tree-borrows", "--panic=abort", "--select", name])
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        assert_eq!(status(&out)["status"], "unsupported", "{name}: {out:?}");
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn tb_moves_one_arc_record_into_and_out_of_wrappers() {
    let fixture = Capture::new(br#"
        #![no_std]
        extern crate alloc;
        use alloc::sync::Arc;
        use core::{marker::PhantomData, ops::Range};
        pub struct Page { bytes: Arc<[u8]>, number: u32 }
        pub struct Entry { page: Page, span: Range<usize>, marker: PhantomData<u64> }
        pub fn pack(page: Page, span: Range<usize>) -> Entry {
            Entry { page, span, marker: PhantomData }
        }
        pub fn unpack(e: Entry) -> (Page, Range<usize>) { (e.page, e.span) }
    "#);
    let out = fixture
        .command()
        .args(["--experimental-tree-borrows", "--panic=abort"])
        .args(["--select=pack", "--select=unpack"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let lean = fixture.lean_source();
    assert!(lean.contains("StructLayout.mk 8589934593 16 3 [0]"));
    assert!(!lean.contains("CoreCallOp."));
}

#[test]
fn tb_refuses_arc_record_drops_calls_and_aliases() {
    let src = br#"
        use std::{mem, sync::Arc};
        pub struct Page { bytes: Arc<[u8]>, number: u32 }
        pub struct Pair { first: Page, second: Page }
        pub struct Raw { page: Page, peer: *mut u8 }
        pub fn count(p: Page) -> Page { let _ = Arc::strong_count(&p.bytes); p }
        pub fn drop_page(p: Page) -> u32 { p.number }
        pub fn sub(p: Page) -> Page { p }
        pub fn call(p: Page) -> Page { sub(p) }
        pub fn borrow(p: Page) -> Page { let _r = &p; p }
        pub fn raw(p: Raw) -> Raw { p }
        pub fn mutable(p: Page, _x: &mut u8) -> Page { p }
        pub fn pair(first: Page, second: Page) -> Pair { Pair { first, second } }
        pub fn duplicate(p: Page) -> Pair {
            let second = unsafe { std::ptr::read(&p) };
            Pair { first: p, second }
        }
        pub fn forged(p: Page) -> Page {
            unsafe { mem::transmute::<Page, Page>(p) }
        }
        pub fn choose(p: Page, q: Page, b: bool) -> Page { if b { p } else { q } }
    "#;
    for name in [
        "count", "drop_page", "call", "borrow", "raw", "mutable", "pair", "duplicate",
        "forged", "choose",
    ] {
        let fixture = Capture::new(src);
        let out = fixture
            .command()
            .args(["--experimental-tree-borrows", "--panic=abort", "--select", name])
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        assert_eq!(status(&out)["status"], "unsupported", "{name}: {out:?}");
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn tb_clones_an_arc_byte_wrapper_only_as_a_standalone_root() {
    let src = br#"
        #![no_std]
        extern crate alloc;
        use alloc::sync::Arc;
        pub struct Page { bytes: Arc<[u8]>, number: u64 }
        pub struct Word { bytes: Arc<[u16]>, number: u64 }
        pub fn checked(p: &Page) -> Page {
            Page { bytes: p.bytes.clone(), number: p.number }
        }
        pub fn bare(p: &Page) -> Arc<[u8]> { p.bytes.clone() }
        pub fn indirect(p: &Page) -> Page { checked(p) }
        pub fn other(p: &Word) -> Word {
            Word { bytes: p.bytes.clone(), number: p.number }
        }
        pub fn extra(p: &Page, _peer: &usize) -> Page {
            Page { bytes: p.bytes.clone(), number: p.number }
        }
        pub fn count(p: &Page) -> Page {
            let _ = Arc::strong_count(&p.bytes);
            Page { bytes: p.bytes.clone(), number: p.number }
        }
    "#;
    let fixture = Capture::new(src);
    let out = fixture
        .command()
        .args(["--experimental-tree-borrows", "--panic=abort", "--select=checked"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let lean = fixture.lean_source();
    assert_eq!(lean.matches("CoreCallOp.arcCloneBytes").count(), 1);
    assert!(!lean.contains("CoreCallOp.arcAsBytes"));

    for (name, panic) in [
        ("bare", "abort"), ("indirect", "abort"), ("other", "abort"),
        ("extra", "abort"), ("count", "abort"), ("checked", "unwind"),
    ] {
        let fixture = Capture::new(src);
        let out = fixture
            .command()
            .args(["--experimental-tree-borrows", "--panic", panic, "--select", name])
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        assert_eq!(status(&out)["status"], "unsupported", "{name}: {out:?}");
        if name == "bare" {
            assert!(stdout(&out).contains("Arc<[u8]> requires a shared reference"));
        }
        fixture.assert_no_capture_artifacts();
    }
}

/// `refsValidInMemTb` in `Trusted.MirSemantics.State` looks for an `Arc` only
/// in structs and enums. Capture refuses every other type that has one. A Rust
/// tuple is a struct in the model.
#[test]
fn tb_refuses_an_arc_in_other_containers() {
    let same = |ty: &str| {
        format!(
            "use std::sync::Arc;
             pub struct Page {{ bytes: Arc<[u8]>, number: u64 }}
             pub fn same(x: {ty}) -> {ty} {{ x }}"
        )
    };
    let args = ["--experimental-tree-borrows", "--panic=abort"];
    let (manifest, _) = captured(&same("(Page, u8)"), &args);
    assert_eq!(body(&manifest, "same")["local_tys"][1]["kind"], "struct");
    for ty in [
        "(Arc<[u8]>, u8)",
        "Option<Arc<[u8]>>",
        "[Arc<[u8]>; 1]",
        "[Page; 1]",
        "&[Page]",
        "&(Arc<[u8]>, u8)",
        "Vec<Page>",
        "Box<Page>",
    ] {
        let reason = refused(&same(ty), &args);
        assert!(reason.contains("Arc<[u8]> requires a shared reference"), "{ty}: {reason}");
    }
}

#[test]
fn tb_reads_a_scalar_in_a_shared_arc_record_only_by_copy() {
    let src = br#"
        use std::sync::Arc;
        pub enum Dir { Next, Prev }
        pub struct Page { pub buf: Arc<[u8]>, pub num: u32 }
        pub struct Leaf { pub page: Page, pub pos: usize, pub len: usize }
        pub struct Cursor { pub path: Vec<Page>, pub leaf: Leaf }
        pub fn index(c: &Cursor, d: Dir) -> usize {
            match d { Dir::Next => c.leaf.pos, Dir::Prev => c.leaf.pos - 1 }
        }
        pub fn has(c: &Cursor, d: Dir) -> bool {
            match d { Dir::Next => c.leaf.pos < c.leaf.len, Dir::Prev => c.leaf.pos > 0 }
        }
        pub fn hidden(c: &Cursor, _: Dir) -> usize { c.path.len() }
        pub fn alias(c: &Cursor, _: Dir) -> usize { let x = &c.leaf.pos; *x }
        pub fn entire(c: &Cursor, _: Dir) -> usize { let _x = &c.leaf; c.leaf.pos }
        pub fn mutable(c: &mut Cursor, _: Dir) -> usize { c.leaf.pos }
        pub fn peer(c: &Cursor, _: &usize) -> usize { c.leaf.pos }
        pub fn ret(c: &Cursor, _: Dir) -> &usize { &c.leaf.pos }
    "#;
    let fixture = Capture::new(src);
    let out = fixture
        .command()
        .args(["--experimental-tree-borrows", "--panic=abort", "--select=index", "--select=has"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    assert!(fixture.lean_source().contains("8589934593"));

    for name in ["hidden", "alias", "entire", "mutable", "peer", "ret"] {
        let fixture = Capture::new(src);
        let out = fixture
            .command()
            .args(["--experimental-tree-borrows", "--panic=abort", "--select", name])
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        assert_eq!(status(&out)["status"], "unsupported", "{name}: {out:?}");
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn tb_copies_an_arc_range_only_to_a_fresh_return_slot() {
    let src = br#"
        #![no_std]
        extern crate alloc;
        use alloc::{sync::Arc, vec::Vec};
        use core::ops::Range;
        pub struct Page { bytes: Arc<[u8]>, number: u64 }
        impl Page {
            fn memory(&self) -> &[u8] { &self.bytes }
        }
        pub struct Entry { page: Page, range: Range<usize> }
        pub fn checked(e: &Entry) -> Vec<u8> {
            e.page.memory()[e.range.clone()].to_vec()
        }
        pub fn whole(e: &Entry) -> Vec<u8> { e.page.memory().to_vec() }
        pub fn indirect(e: &Entry) -> Vec<u8> { checked(e) }
        pub fn observe(e: &Entry) -> usize {
            let v = e.page.memory()[e.range.clone()].to_vec();
            v.len()
        }
        pub fn reuse(e: &Entry) -> Vec<u8> {
            let mut v = e.page.memory()[e.range.clone()].to_vec();
            v.push(0);
            v
        }
        pub fn other(s: &[u16]) -> Vec<u16> { s.to_vec() }
        pub fn bytes(s: &[u8]) -> Vec<u8> { s.to_vec() }
    "#;
    let fixture = Capture::new(src);
    let out = fixture
        .command()
        .args(["--experimental-tree-borrows", "--panic=abort", "--select=checked", "--select=bytes"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let lean = fixture.lean_source();
    assert_eq!(lean.matches("CoreCallOp.sliceToVecBytes").count(), 2);
    assert_eq!(lean.matches("CoreCallOp.arcAsBytes").count(), 1);

    for name in ["whole", "indirect", "observe", "reuse", "other"] {
        let fixture = Capture::new(src);
        let out = fixture
            .command()
            .args(["--experimental-tree-borrows", "--panic=abort", "--select", name])
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        assert_eq!(status(&out)["status"], "unsupported", "{name}: {out:?}");
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn tb_captures_only_shared_arc_byte_views() {
    let src = br#"
        #![no_std]
        extern crate alloc;
        use alloc::sync::Arc;
        pub struct Page { bytes: Arc<[u8]>, number: u64 }
        pub struct Accessor<'a> { page: &'a Page }
        pub fn memory(p: &Page) -> &[u8] { p.bytes.as_ref() }
        pub fn deref(p: &Page) -> &[u8] { &p.bytes }
        pub fn nested<'a>(a: &'a Accessor<'a>) -> &'a [u8] { a.page.bytes.as_ref() }
        pub fn owned(p: Arc<[u8]>) -> Arc<[u8]> { p }
        pub fn clone(p: &Page) -> Arc<[u8]> { p.bytes.clone() }
        pub fn mutable(p: &mut Page) -> &[u8] { p.bytes.as_ref() }
        pub fn raw(_p: *const Page) -> usize { 0 }
        pub fn other(p: &Arc<[u16]>) -> &[u16] { p.as_ref() }
        pub fn strong(p: &Page) -> usize { Arc::strong_count(&p.bytes) }
        pub fn shared(p: &Page, q: &Page) -> bool { memory(p).len() == deref(q).len() }
        pub fn independent(s: &[u8]) -> usize { unsafe { *s.as_ptr() as usize } }
        pub fn direct(p: &Page, dst: &mut u8) -> usize { *dst = 1; memory(p).len() }
        pub fn alias(p: &Page, dst: *mut u8) -> usize {
            unsafe { *dst = 1 };
            memory(p).len()
        }
        pub fn transitive(p: &Page) -> usize { independent(memory(p)) }
        pub fn indirect(p: &Page, f: fn(&[u8]) -> usize) -> usize { f(memory(p)) }
        #[repr(transparent)]
        pub struct Other(*const [u8]);
        pub fn forged(p: &Other) -> &Arc<[u8]> { unsafe { core::mem::transmute(p) } }
        pub fn erased(p: &Page) -> &u128 { unsafe { core::mem::transmute(&p.bytes) } }
        pub fn cast(p: &Page) -> *const u8 { &p.bytes as *const _ as *const u8 }
        pub fn moved(p: &Page) -> Arc<[u8]> { unsafe { core::ptr::read(&p.bytes) } }
    "#;
    let good = Capture::new(src);
    let out = good
        .command()
        .args(["--experimental-tree-borrows", "--panic=abort"])
        .args(["--select=memory", "--select=deref", "--select=nested"])
        .args(["--select=shared", "--select=independent"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let lean = good.lean_source();
    assert_eq!(lean.matches("CoreCallOp.arcAsBytes").count(), 3);
    assert!(lean.contains("StructLayout.mk 8589934593 16 3 [0]"));
    assert!(lean.contains("MirTy.rawPtr Trusted.MirAst.Mutability.shared"));
    for name in ["direct", "alias", "transitive", "indirect"] {
        let bad = Capture::new(src);
        let mut command = bad.command();
        command.args(["--experimental-tree-borrows", "--panic=abort", "--select", name]);
        // Supply a compatible target for the caller’s function pointer.
        if name == "indirect" {
            command.arg("--select=independent");
        }
        let out = command.output().unwrap();
        let fail = status(&out);
        assert_eq!(out.status.code(), Some(1), "{name}: {fail}");
        assert_eq!(fail["status"], "unsupported", "{name}: {fail}");
        assert!(stdout(&out).contains("writable or raw alias"), "{name}: {fail}");
        bad.assert_no_capture_artifacts();
    }
    for name in [
        "memory", "owned", "clone", "mutable", "raw", "other", "strong", "forged", "erased",
        "cast", "moved",
    ] {
        let bad = Capture::new(src);
        let mut command = bad.command();
        if name != "memory" {
            command.arg("--experimental-tree-borrows");
        }
        let out = command.args(["--panic=abort", "--select", name]).output().unwrap();
        let fail = status(&out);
        assert_eq!(out.status.code(), Some(1), "{name}: {fail}");
        assert_eq!(fail["status"], "unsupported", "{name}: {fail}");
        bad.assert_no_capture_artifacts();
    }
}

#[test]
fn captures_cow_byte_conversions_without_erasing_the_variant() {
    let src = br#"
        #![no_std]
        extern crate alloc;
        use alloc::borrow::Cow;
        use alloc::vec::Vec;
        pub fn borrowed(left: &[u8]) -> Cow<'_, [u8]> { Cow::Borrowed(left) }
        pub fn made(b: Vec<u8>) -> Cow<'static, [u8]> { Cow::Owned(b) }
        pub fn len(c: &Cow<'_, [u8]>) -> usize { c.len() }
        pub fn view<'a>(c: &'a Cow<'_, [u8]>) -> &'a [u8] { c.as_ref() }
        pub fn copied<'a>(c: &Cow<'a, [u8]>) -> Cow<'a, [u8]> { c.clone() }
        pub fn owned(c: Cow<'_, [u8]>) -> Vec<u8> { c.into_owned() }
        pub fn from_slice(s: &[u8]) -> Cow<'_, [u8]> { Cow::from(s) }
        pub fn from_vec(v: Vec<u8>) -> Cow<'static, [u8]> { Cow::from(v) }
        pub fn into_slice(s: &[u8]) -> Cow<'_, [u8]> { s.into() }
        pub fn into_vec(v: Vec<u8>) -> Cow<'static, [u8]> { v.into() }
        pub fn match_it(s: Cow<'_, [u8]>) -> usize {
            match s { Cow::Borrowed(b) => b.len(), Cow::Owned(v) => v.len() + 8 }
        }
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
        let lean = fixture.lean_source();
        for (op, count) in [
            ("cowAsBytes", 2),
            ("cowClone", 1),
            ("cowFromSlice", 2),
            ("cowFromVec", 2),
            ("cowIntoOwned", 1),
        ] {
            assert_eq!(lean.matches(&format!("CoreCallOp.{op}")).count(), count, "{op}: {lean}");
        }
        for src in [
            &b"pub fn selected(s: &[u16]) -> std::borrow::Cow<'_, [u16]> { s.into() }"[..],
            b"pub fn selected(s: &str) -> std::borrow::Cow<'_, str> { s.into() }",
        ] {
            let bad = Capture::new(src);
            let out = bad
                .command()
                .args(flags)
                .args(["--select=selected", "--panic=abort"])
                .output()
                .unwrap();
            let fail = status(&out);
            assert_eq!(out.status.code(), Some(1), "{flags:?}: {fail}");
            assert_eq!(fail["status"], "unsupported", "{fail}");
            assert!(fail["unsupported"][0]["reason"].as_str().unwrap().contains("Cow"), "{fail}");
            bad.assert_no_capture_artifacts();
        }
    }
}

#[test]
fn captures_byte_key_calls_in_both_profiles() {
    let src = br#"
        #![no_std]
        use core::cmp::Ordering;
        pub fn cmp(a: &[u8], b: &[u8]) -> Ordering { a.cmp(b) }
        pub fn fwd(a: &[u8], b: &[u8]) -> Ordering { Ord::cmp(&a, &b) }
        pub fn lt(a: &[u8], b: &[u8]) -> bool { a < b }
        pub fn le(a: &[u8], b: &[u8]) -> bool { a <= b }
        pub fn gt(a: &[u8], b: &[u8]) -> bool { a > b }
        pub fn ge(a: &[u8], b: &[u8]) -> bool { a >= b }
        pub fn eq(a: &[u8], b: &[u8]) -> bool { a == b }
        pub fn ne(a: &[u8], b: &[u8]) -> bool { a != b }
        pub fn is_lt(o: Ordering) -> bool { o.is_lt() }
        pub fn is_le(o: Ordering) -> bool { o.is_le() }
        pub fn is_gt(o: Ordering) -> bool { o.is_gt() }
        pub fn is_ge(o: Ordering) -> bool { o.is_ge() }
        pub fn is_eq(o: Ordering) -> bool { o.is_eq() }
        pub fn is_ne(o: Ordering) -> bool { o.is_ne() }
        pub fn ord_eq(a: Ordering, b: Ordering) -> bool { a == b }
        pub fn ord_ne(a: Ordering, b: Ordering) -> bool { a != b }
        pub fn key_bytes(a: &[u8; 8]) -> &[u8] { a.as_ref() }
        pub fn words(a: &[u16; 0]) -> &[u16] { a.as_ref() }
    "#;
    for flags in [&[][..], &["--experimental-tree-borrows"][..]] {
        let cap = Capture::new(src);
        let out =
            cap.command().args(flags).args(["--scope=crate", "--panic=abort"]).output().unwrap();
        assert!(out.status.success(), "{flags:?}: {}\n{}", stdout(&out), stderr(&out));
        let lean = cap.lean_source();
        for op in ["lt", "le", "gt", "ge", "eq", "ne"] {
            for (ctor, suffix) in [("orderingTest", ""), ("byteSliceCmp", " true")] {
                let needle = format!("CoreCallOp.{ctor} Trusted.MirAst.BinOp.{op}{suffix})");
                assert_eq!(lean.matches(&needle).count(), 1, "{needle}: {lean}");
            }
        }
        for flag in ["true", "false"] {
            let needle = format!("CoreCallOp.byteSliceCmp Trusted.MirAst.BinOp.cmp {flag}");
            assert_eq!(lean.matches(&needle).count(), 1, "{lean}");
            assert_eq!(lean.matches(&format!("CoreCallOp.orderingEq {flag}")).count(), 1);
        }
        assert_eq!(lean.matches("CoreCallOp.arrayAsSlice").count(), 2);

        let bad = Capture::new(
            b"pub fn selected(a: &&mut u8, b: &&mut u8) -> core::cmp::Ordering { a.cmp(b) }",
        );
        let out = bad
            .command()
            .args(flags)
            .args(["--select=selected", "--panic=abort"])
            .output()
            .unwrap();
        let fail = status(&out);
        assert_eq!(out.status.code(), Some(1), "{flags:?}: {fail}");
        assert_eq!(fail["status"], "unsupported", "{fail}");
        assert!(fail["unsupported"][0]["reason"].as_str().unwrap().contains("Ord::cmp"), "{fail}");
        bad.assert_no_capture_artifacts();
    }
}

#[test]
fn captures_unsigned_midpoints_and_binary_search_in_both_profiles() {
    let src = br#"
        use core::cmp::Ordering;

        pub fn m8(a: u8, b: u8) -> u8 { a.midpoint(b) }
        pub fn m16(a: u16, b: u16) -> u16 { a.midpoint(b) }
        pub fn m32(a: u32, b: u32) -> u32 { a.midpoint(b) }
        pub fn m64(a: u64, b: u64) -> u64 { a.midpoint(b) }
        pub fn m128(a: u128, b: u128) -> u128 { a.midpoint(b) }
        pub fn mid(a: usize, b: usize) -> usize { a.midpoint(b) }

        pub fn position(keys: &[u64], q: u64) -> (usize, bool) {
            let mut lo = 0;
            let mut hi = keys.len();
            while lo < hi {
                let mid = lo.midpoint(hi);
                match q.cmp(&keys[mid]) {
                    Ordering::Less => hi = mid,
                    Ordering::Equal => return (mid, true),
                    Ordering::Greater => lo = mid + 1,
                }
            }
            (lo, false)
        }
    "#;
    for flags in [&[][..], &["--experimental-tree-borrows"][..]] {
        let cap = Capture::new(src);
        let out =
            cap.command().args(flags).args(["--scope=crate", "--panic=abort"]).output().unwrap();
        assert!(out.status.success(), "{flags:?}: {}\n{}", stdout(&out), stderr(&out));
        let lean = cap.lean_source();
        for width in ["i8", "i16", "i32", "i64", "i128", "isize"] {
            let op = format!("CoreCallOp.numMidpoint Trusted.MirAst.IntWidth.{width} false");
            assert_eq!(lean.matches(&op).count(), if width == "isize" { 2 } else { 1 }, "{lean}");
        }

        let bad = Capture::new(b"pub fn selected(a: i8, b: i8) -> i8 { a.midpoint(b) }");
        let out = bad
            .command()
            .args(flags)
            .args(["--select=selected", "--panic=abort"])
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(1), "{flags:?}: {out:?}");
        let fail = status(&out);
        assert_eq!(fail["status"], "unsupported", "{fail}");
        let reason = fail["unsupported"][0]["reason"].as_str().unwrap_or("");
        assert!(reason.contains("core::num::<impl i8>::midpoint"), "{fail}");
        bad.assert_no_capture_artifacts();
    }
}

#[test]
fn captures_core_scalar_ops_and_slice_get_unchecked_int_slices() {
    let src = b"\
        pub fn core_scalar_and_layout(a: u64, b: i16, c: u16, d: u64, e: [u8; 2], f: [u8; 4], sh: u32) -> (u32, u32, u32, u32, u16, u64, u64, Option<u64>, Option<i16>, (u64, bool), (i64, bool), usize, usize, usize, u16, i32) {\n\
            let o1 = a.count_ones();\n\
            let o2 = b.count_ones();\n\
            let z1 = a.trailing_zeros();\n\
            let z2 = b.trailing_zeros();\n\
            let p2 = c.next_power_of_two();\n\
            let nm = d.next_multiple_of(8);\n\
            let dc = d.div_ceil(8);\n\
            let cs_u = a.checked_shl(sh);\n\
            let cs_i = b.checked_shl(sh);\n\
            let om_u = a.overflowing_mul(d);\n\
            let sa = b as i64;\n\
            let om_i = sa.overflowing_mul(3);\n\
            let sz_opt = core::mem::size_of::<Option<u64>>();\n\
            let sz_slice_ref = core::mem::size_of::<&[u16]>();\n\
            let sz_arr = core::mem::size_of::<[u8; 4]>();\n\
            let from_u = u16::from_le_bytes(e);\n\
            let from_i = i32::from_le_bytes(f);\n\
            (o1, o2, z1, z2, p2, nm, dc, cs_u, cs_i, om_u, om_i, sz_opt, sz_slice_ref, sz_arr, from_u, from_i)\n\
        }\n\
        pub unsafe fn core_slice_get_unchecked<'a>(s16: &'a [u16], s32: &'a [i32], idx: usize, start: usize, end: usize) -> (&'a [u16], &'a [u16], &'a [i32], &'a u16) {\n\
            let p1 = unsafe { s16.get_unchecked(..end) };\n\
            let p2 = unsafe { s16.get_unchecked(start..) };\n\
            let p3 = unsafe { s32.get_unchecked(start..end) };\n\
            let p4 = unsafe { s16.get_unchecked(idx) };\n\
            (p1, p2, p3, p4)\n\
        }\n";
    let cap = Capture::new(src);
    let out = cap
        .command()
        .args(["--select=core_scalar_and_layout", "--select=core_slice_get_unchecked"])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "core scalar ops capture failed:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let manifest = cap.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2, "{manifest}");
    let lean_path = cap.output.join("Captured.lean");
    let lean = std::fs::read_to_string(&lean_path).unwrap();
    for needle in [
        "CoreCallOp.sliceGetUncheckedRangeTo",
        "CoreCallOp.sliceGetUncheckedRangeFrom",
        "CoreCallOp.sliceGetUncheckedRange",
        "CoreCallOp.sliceGetUncheckedIndex",
        "CoreCallOp.numNextMultipleOf",
        "CoreCallOp.numDivCeil",
        "CoreCallOp.numCheckedShl",
        "CoreCallOp.numCountOnes",
        "CoreCallOp.numTrailingZeros",
        "CoreCallOp.numNextPowerOfTwo",
        "CoreCallOp.numOverflowingMul",
        "CoreCallOp.memSizeOf",
        "CoreCallOp.intFromLeBytes",
    ] {
        assert!(lean.contains(needle), "missing {needle} in:\n{lean}");
    }
    compile_captured_lean_if_trusted_sources_present(&lean_path);
}

#[test]
fn captures_array_index_ranges_in_profile_v2() {
    let source = b"\
        pub fn sub_shared<'a>(a: &'a [u8; 8], s: usize, e: usize) -> &'a [u8] {\n\
            &a[s..e]\n\
        }\n\
        pub fn sub_mut<'a>(a: &'a mut [u16; 4], s: usize, e: usize) -> &'a mut [u16] {\n\
            &mut a[s..e]\n\
        }\n\
        pub fn from_shared<'a>(a: &'a [u8; 8], s: usize) -> &'a [u8] {\n\
            &a[s..]\n\
        }\n\
        pub fn from_mut<'a>(a: &'a mut [u8; 8], s: usize) -> &'a [u8] {\n\
            &mut a[s..]\n\
        }\n\
        pub fn prefix(a: &[u8; 8], end: usize) -> &[u8] { &a[..end] }\n\
        pub fn prefix_mut(a: &mut [u8; 8], end: usize) -> &mut [u8] { &mut a[..end] }\n\
        pub fn zero_prefix_len(n: usize) -> usize {\n\
            let zeros = [0u8; 8];\n\
            zeros[0..n].len()\n\
        }\n";
    let fixture = Capture::new(source);
    let output = fixture.command().arg("--scope=crate").output().unwrap();
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    let json = fixture.manifest();
    assert_eq!(json["program"]["mir_profile_version"], 2, "{json}");
    let lean_path = fixture.output.join("Captured.lean");
    let lean = std::fs::read_to_string(&lean_path).unwrap();
    assert!(lean.contains("CoreCallOp.sliceIndexRange Trusted.MirAst.Mutability.shared"), "{lean}");
    assert!(lean.contains("CoreCallOp.sliceIndexRange Trusted.MirAst.Mutability.mut"), "{lean}");
    assert!(
        lean.contains("CoreCallOp.sliceIndexRangeFrom Trusted.MirAst.Mutability.shared"),
        "{lean}"
    );
    assert!(
        lean.contains("CoreCallOp.sliceIndexRangeFrom Trusted.MirAst.Mutability.mut"),
        "{lean}"
    );
    for mutability in ["shared", "mut"] {
        let prefix = format!("CoreCallOp.sliceIndexRangeTo Trusted.MirAst.Mutability.{mutability}");
        assert!(lean.contains(&prefix), "{lean}");
    }
    compile_captured_lean_if_trusted_sources_present(&lean_path);
}

#[test]
fn captures_checked_slice_calls() {
    let fixture = Capture::new(
        br#"
        pub fn a(d: &[u8]) -> u8 { *d.last().unwrap() }
        pub fn b(d: &[u8], i: usize) -> Option<&u8> { d.get(i) }
        pub fn c(d: &[u8], n: usize) -> &[u8] { &d[..n] }
        pub fn e(dst: &mut [u8], src: &[u8]) { dst.copy_from_slice(src) }
        pub fn f(d: &mut [u8]) -> usize {
            let (c, r) = d.as_chunks_mut::<8>();
            c.len() ^ r.len()
        }
        pub fn stripes(d: &[[u8; 64]], n: usize) -> usize { d.split_at(n).1.len() }
        pub fn copy_words(dst: &mut [u16], src: &[u16]) { dst.copy_from_slice(src) }
        pub fn zero(d: &mut [u8]) -> usize { d.as_chunks_mut::<0>().0.len() }
        pub fn get_u32(data: &[u8], i: usize) -> u32 {
            u32::from_le_bytes(data[i * 4..(i + 1) * 4].try_into().unwrap())
        }
        pub fn hash64_1to3(data: &[u8], secret: &[u8], seed: u64) -> u64 {
            let first = u32::from(data[0]);
            let middle = u32::from(data[data.len() >> 1]);
            let last = u32::from(*data.last().unwrap());
            let packed = first << 16 | middle << 24 | last | (data.len() as u32) << 8;
            let key = u64::from(get_u32(secret, 0) ^ get_u32(secret, 1));
            let x = key.wrapping_add(seed) ^ u64::from(packed);
            let x = (x ^ (x >> 33)).wrapping_mul(0xC2B2AE3D27D4EB4F);
            let x = (x ^ (x >> 29)).wrapping_mul(0x165667B19E3779F9);
            x ^ (x >> 32)
        }
        "#,
    );
    let output =
        fixture.command().args(["--scope=crate", "--shard-min-bodies=100"]).output().unwrap();
    assert!(output.status.success(), "{}\n{}", stdout(&output), stderr(&output));
    let lean = fixture.lean_source();
    for (name, expected) in [
        ("sliceLast", 2),
        ("sliceSplitAt", 1),
        ("sliceGet", 1),
        ("sliceIndexRangeTo", 1),
        ("sliceCopyFromSlice", 2),
        ("sliceAsChunksMut", 2),
        ("optionUnwrap", 2),
    ] {
        let needle = format!("Trusted.MirAst.CoreCallOp.{name} ");
        assert_eq!(lean.matches(&needle).count(), expected, "{needle} in {lean}");
    }

    // A range index returns a slice and must not select the element op.
    let neg = Capture::new(b"pub fn selected(d: &[u8]) -> Option<&[u8]> { d.get(..1) }");
    let out = neg.selected_command().output().unwrap();
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let failure = status(&out);
    assert!(failure.to_string().contains("index type (expected usize)"), "{failure}");
    neg.assert_no_capture_artifacts();
}

#[test]
fn checked_byte_range_preserves_the_option_and_try_branch() {
    let fixture = Capture::new(
        br#"
        pub fn selected(s: &[u8], first: usize, last: usize) -> Option<usize> {
            Some(s.get(first..last)?.len())
        }
        "#,
    );
    let out = fixture.selected_command().output().unwrap();
    assert!(out.status.success(), "{out:?}");
    let lean = fixture.lean_source();
    for op in ["sliceGetRange", "tryBranchOption", "fromResidualOption"] {
        assert_eq!(lean.matches(&format!("CoreCallOp.{op} ")).count(), 1, "{lean}");
    }
    for src in [
        "pub fn selected(s: &[u16]) -> Option<&[u16]> { s.get(0..1) }",
        "pub fn selected(s: &[u8]) -> Option<&[u8]> { s.get(0..) }",
    ] {
        let bad = Capture::new(src.as_bytes());
        let out = bad.selected_command().output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{out:?}");
        let refusal = status(&out);
        assert_eq!(refusal["status"], "unsupported", "{refusal}");
        assert!(refusal.to_string().contains("index type (expected usize)"), "{refusal}");
        bad.assert_no_capture_artifacts();
    }
}

#[test]
fn tree_borrows_captures_checked_ranges_and_both_slice_copies() {
    let fixture = Capture::new(
        br#"
        pub fn read(p: &[u8], i: usize) -> Option<&[u8]> { p.get(i..i+4) }
        pub fn write(p: &mut [u8], i: usize, bytes: &[u8]) {
            p[i..i+4].copy_from_slice(bytes);
        }
        pub fn shift(p: &mut [u16], a: usize, b: usize, dst: usize) {
            p.copy_within(a..b, dst);
        }
        "#,
    );
    let out = fixture
        .command()
        .args(["--experimental-tree-borrows", "--select=read", "--select=write", "--select=shift"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let lean = fixture.lean_source();
    for op in ["sliceGetRange", "sliceCopyFromSlice", "sliceCopyWithin"] {
        assert_eq!(lean.matches(&format!("CoreCallOp.{op} ")).count(), 1, "{lean}");
    }

    for source in [
        "pub fn selected(d: &[u8]) -> Option<&[u8]> { d.get(..1) }",
        "pub fn selected(d: &mut [u8]) { d.copy_within(1.., 0); }",
        "pub fn selected(d: &mut [u8], r: core::ops::RangeInclusive<usize>) {
             d.copy_within(r, 0);
         }",
        r#"
        use core::ops::{Bound, RangeBounds};
        struct Custom;
        impl RangeBounds<usize> for Custom {
            fn start_bound(&self) -> Bound<&usize> { panic!() }
            fn end_bound(&self) -> Bound<&usize> { Bound::Unbounded }
        }
        pub fn selected(d: &mut [u8]) { d.copy_within(Custom, 0); }
        "#,
    ] {
        let fixture = Capture::new(source.as_bytes());
        let out = fixture.selected_command().arg("--experimental-tree-borrows").output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{out:?}");
        assert!(status(&out).to_string().contains("expected Range<usize>"), "{out:?}");
        fixture.assert_no_capture_artifacts();
    }
}

/// Non-`usize` owned-data `core::ops::{Range, RangeTo, RangeFrom}<I>` lower to
/// `tcx.layout_of`-verified synthetic `MirTy.struct_` values (keyed by
/// canonical defining paths, so `std::ops::Range<u64>` and
/// `core::ops::Range<u64>` share one layout id and `RangeTo<u64>` vs
/// `RangeFrom<u64>` stay distinct), while `Range`/`RangeTo`/`RangeFrom<usize>`
/// stay on `MirTy.{range,rangeTo,rangeFrom}` so existing `SliceIndex`
/// contracts remain unchanged.
#[test]
fn profile_v2_lowers_non_usize_owned_ranges_to_layout_structs() {
    let src = br#"
        use core::ops::{Range, RangeFrom, RangeTo};
        pub use core::ops::Range as AliasedRange;

        #[derive(Clone, Copy)]
        pub struct LocalOffset {
            pub page: u32,
            pub byte: u16,
        }

        const CONST_RANGE_U64: Range<u64> = 1..5;
        const CONST_RANGE_TO_U64: RangeTo<u64> = ..9;
        const CONST_RANGE_UNIT: Range<()> = ()..();

        pub fn make_and_read_u64(a: u64, b: u64) -> u64 {
            let r: Range<u64> = a..b;
            r.end.wrapping_sub(r.start)
        }

        pub fn via_std_and_alias(r: std::ops::Range<u64>, s: AliasedRange<u64>) -> u64 {
            r.start.wrapping_add(s.end)
        }

        pub fn mutate_range(r: &mut Range<u64>, delta: u64) -> u64 {
            r.start = r.start.wrapping_add(delta);
            r.end.wrapping_sub(r.start)
        }

        pub fn range_to_and_from_u64(a: u64, b: u64) -> u64 {
            let rt: RangeTo<u64> = ..b;
            let rf: RangeFrom<u64> = a..;
            rt.end.wrapping_sub(rf.start)
        }

        pub fn small_and_signed_ranges(a: u32, b: u8, c: i64, d: isize) -> i64 {
            let r32: Range<u32> = 0..a;
            let r8: Range<u8> = 0..b;
            let ri64: Range<i64> = c..10;
            let risize: Range<isize> = d..10;
            ri64.start
                .wrapping_add(r32.end as i64)
                .wrapping_add(r8.end as i64)
                .wrapping_add(risize.start as i64)
        }

        pub fn zst_ranges() -> (Range<()>, RangeTo<()>, RangeFrom<()>) {
            (CONST_RANGE_UNIT, ..(), ()..)
        }

        pub fn nested_and_containers(
            opt: Option<Range<u64>>,
            res: Result<Range<u64>, u32>,
            nested: Range<Range<u64>>,
            local: Range<LocalOffset>,
            pair: (Range<u64>, u8),
        ) -> u64 {
            let from_opt = match opt {
                Some(r) => r.start,
                None => 0,
            };
            let from_res = match res {
                Ok(r) => r.end,
                Err(code) => code as u64,
            };
            let from_nested = nested.start.start.wrapping_add(nested.end.end);
            let from_local = local.end.page as u64;
            let from_pair = pair.0.start.wrapping_add(pair.1 as u64);
            let from_consts = CONST_RANGE_U64.start.wrapping_add(CONST_RANGE_TO_U64.end);
            let size_u64 = core::mem::size_of::<Range<u64>>() as u64;
            from_opt
                .wrapping_add(from_res)
                .wrapping_add(from_nested)
                .wrapping_add(from_local)
                .wrapping_add(from_pair)
                .wrapping_add(from_consts)
                .wrapping_add(size_u64)
        }

        // `usize` ranges remain on `MirTy.{range,rangeTo,rangeFrom}` so slice
        // indexing contracts stay untouched.
        pub fn usize_slice_ranges<'a>(s: &'a [u8], a: usize, b: usize) -> (&'a [u8], &'a [u8], &'a [u8]) {
            let sub = &s[a..b];
            let tail = &s[a..];
            let head = unsafe { s.get_unchecked(..b) };
            (sub, tail, head)
        }
    "#;
    let fixture = Capture::new(src);
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));

    // Heap-owning containers (`Vec<Range<u64>>`, `Box<Range<u64>>`, and
    // `Range<Box<u64>>` with drop glue) also capture under `--panic=abort`.
    let heap_src = br#"
        use core::ops::Range;

        pub fn vec_and_box_ranges(v: Vec<Range<u64>>, b: Box<Range<u64>>) -> u64 {
            let r: &Range<u64> = &*b;
            (v.len() as u64).wrapping_add(r.end)
        }

        pub fn heap_range_drop(a: u64, b: u64) -> u64 {
            let r: Range<Box<u64>> = Box::new(a)..Box::new(b);
            (*r.start).wrapping_add(*r.end)
        }
    "#;
    let heap_fixture = Capture::new(heap_src);
    let heap_out =
        heap_fixture.command().args(["--scope=crate", "--panic=abort"]).output().unwrap();
    assert!(heap_out.status.success(), "{}\n{}", stdout(&heap_out), stderr(&heap_out));
    let heap_manifest = heap_fixture.manifest();
    let mut heap_structs = Vec::new();
    collect_structs(&heap_manifest, &mut heap_structs);
    assert!(
        heap_structs.iter().any(|s| {
            s["fields"]
                .as_array()
                .is_some_and(|f| f.len() == 2 && f[0]["kind"] == "box" && f[1]["kind"] == "box")
        }),
        "expected synthetic Range<Box<u64>> struct: {heap_manifest}"
    );

    let manifest = fixture.manifest();
    let mut structs = Vec::new();
    collect_structs(&manifest, &mut structs);

    let canonical_id = |key: &str| -> u64 {
        let digest = Sha256::digest(key.as_bytes());
        u64::from(u32::from_be_bytes([digest[0], digest[1], digest[2], digest[3]]))
    };
    let expected_range_u64_id = canonical_id("anneal:adt:v1:core::ops::range::Range<u64>");
    let expected_range_to_u64_id = canonical_id("anneal:adt:v1:core::ops::range::RangeTo<u64>");
    let expected_range_from_u64_id = canonical_id("anneal:adt:v1:core::ops::range::RangeFrom<u64>");
    assert_ne!(expected_range_to_u64_id, expected_range_from_u64_id);

    // Every occurrence of `Range<u64>` (whether via `core::ops::Range`,
    // `std::ops::Range`, `AliasedRange`, `Option`, `Vec`, `Box`, or `Result`)
    // carries the canonical defining-path id and `rustc`'s 16-byte layout.
    let range_u64_structs: Vec<&Value> = structs
        .iter()
        .filter(|s| s["layout"]["id"].as_u64() == Some(expected_range_u64_id))
        .collect();
    assert!(!range_u64_structs.is_empty(), "{manifest}");
    for s in &range_u64_structs {
        assert_eq!(*s, range_u64_structs[0], "Range<u64> struct must be canonical");
        assert_eq!(s["layout"]["size"], 16, "{s}");
        assert_eq!(s["layout"]["align_log2"], 3, "{s}");
        assert_eq!(s["layout"]["field_offsets"], serde_json::json!([0, 8]), "{s}");
        assert_eq!(s["fields"].as_array().unwrap().len(), 2, "{s}");
    }

    // `RangeTo<u64>` and `RangeFrom<u64>` share an 8-byte layout but keep
    // distinct canonical ids.
    for (label, id) in
        [("RangeTo<u64>", expected_range_to_u64_id), ("RangeFrom<u64>", expected_range_from_u64_id)]
    {
        let found = structs
            .iter()
            .find(|s| s["layout"]["id"].as_u64() == Some(id))
            .unwrap_or_else(|| panic!("missing synthetic struct for {label}: {manifest}"));
        assert_eq!(found["layout"]["size"], 8, "{label}: {found}");
        assert_eq!(found["layout"]["align_log2"], 3, "{label}: {found}");
        assert_eq!(found["layout"]["field_offsets"], serde_json::json!([0]), "{label}: {found}");
    }

    // `Range<u32>` has size 8, align 4, offsets [0, 4]; `Range<()>` is ZST.
    let range_u32_id = canonical_id("anneal:adt:v1:core::ops::range::Range<u32>");
    let range_u32 = structs
        .iter()
        .find(|s| s["layout"]["id"].as_u64() == Some(range_u32_id))
        .unwrap_or_else(|| panic!("missing Range<u32>: {manifest}"));
    assert_eq!(range_u32["layout"]["size"], 8, "{range_u32}");
    assert_eq!(range_u32["layout"]["align_log2"], 2, "{range_u32}");
    assert_eq!(range_u32["layout"]["field_offsets"], serde_json::json!([0, 4]), "{range_u32}");

    let range_unit_id = canonical_id("anneal:adt:v1:core::ops::range::Range<()>");
    let range_unit = structs
        .iter()
        .find(|s| s["layout"]["id"].as_u64() == Some(range_unit_id))
        .unwrap_or_else(|| panic!("missing Range<()>: {manifest}"));
    assert_eq!(range_unit["layout"]["size"], 0, "{range_unit}");
    assert_eq!(range_unit["layout"]["align_log2"], 0, "{range_unit}");
    assert_eq!(range_unit["layout"]["field_offsets"], serde_json::json!([0, 0]), "{range_unit}");

    // `Range<usize>` / `RangeTo<usize>` / `RangeFrom<usize>` must NOT be
    // lowered to `MirTy.struct_`; they stay on
    // `MirTy.{range,rangeTo,rangeFrom}`.
    for usize_key in [
        "anneal:adt:v1:core::ops::range::Range<usize>",
        "anneal:adt:v1:core::ops::range::RangeTo<usize>",
        "anneal:adt:v1:core::ops::range::RangeFrom<usize>",
    ] {
        let forbidden_id = canonical_id(usize_key);
        assert!(
            !structs.iter().any(|s| s["layout"]["id"].as_u64() == Some(forbidden_id)),
            "usize range `{usize_key}` must stay on MirTy.range*, not MirTy.struct_"
        );
    }

    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    assert!(
        lean.contains(&format!("StructLayout.mk {expected_range_u64_id} 16 3 [0, 8]")),
        "{lean}"
    );
    assert!(lean.contains("Trusted.MirAst.Rvalue.aggregateStruct"), "{lean}");
    assert!(lean.contains("Trusted.MirAst.MirTy.range "), "{lean}");
    assert!(lean.contains("Trusted.MirAst.MirTy.rangeFrom "), "{lean}");
    assert!(lean.contains("Trusted.MirAst.MirTy.rangeTo "), "{lean}");
    assert!(lean.contains("Trusted.MirAst.Rvalue.aggregateRange "), "{lean}");
    assert!(lean.contains("Trusted.MirAst.Rvalue.aggregateRangeFrom "), "{lean}");
    assert!(lean.contains("Trusted.MirAst.Rvalue.aggregateRangeTo "), "{lean}");
}

/// `RangeInclusive<I>`, `RangeToInclusive<I>` (across integer widths including
/// `usize` and `isize`), and `RangeFull` lower to layout-verified synthetic
/// `MirTy.struct_` values, and `const` `RangeInclusive` / `RangeFull` items
/// capture cleanly under `--scope=crate`.
#[test]
fn profile_v2_lowers_range_inclusive_to_inclusive_and_full_to_synthetic_structs() {
    let source = br#"
use core::ops::{RangeFull, RangeInclusive, RangeToInclusive};

const CONST_INC: RangeInclusive<u32> = 1..=5;
const CONST_FULL: RangeFull = ..;

pub fn inc_u8_id(r: RangeInclusive<u8>) -> RangeInclusive<u8> { r }
pub fn inc_u16_id(r: RangeInclusive<u16>) -> RangeInclusive<u16> { r }
pub fn inc_u32_id(r: RangeInclusive<u32>) -> RangeInclusive<u32> { r }
pub fn inc_u64_id(r: RangeInclusive<u64>) -> RangeInclusive<u64> { r }
pub fn inc_u128_id(r: RangeInclusive<u128>) -> RangeInclusive<u128> { r }
pub fn inc_i8_id(r: RangeInclusive<i8>) -> RangeInclusive<i8> { r }
pub fn inc_i16_id(r: RangeInclusive<i16>) -> RangeInclusive<i16> { r }
pub fn inc_i32_id(r: RangeInclusive<i32>) -> RangeInclusive<i32> { r }
pub fn inc_i64_id(r: RangeInclusive<i64>) -> RangeInclusive<i64> { r }
pub fn inc_i128_id(r: RangeInclusive<i128>) -> RangeInclusive<i128> { r }
pub fn inc_isize_id(r: RangeInclusive<isize>) -> RangeInclusive<isize> { r }
pub fn inc_usize_id(r: RangeInclusive<usize>) -> RangeInclusive<usize> { r }
pub fn inc_const_val() -> RangeInclusive<u32> { CONST_INC }
pub fn inc_size_of() -> usize { core::mem::size_of::<RangeInclusive<u32>>() }
pub fn to_inc_u16_make(end: u16) -> RangeToInclusive<u16> { ..=end }
pub fn to_inc_usize_end(r: RangeToInclusive<usize>) -> usize { r.end }
pub fn full_make() -> RangeFull { .. }
pub fn full_const_val() -> RangeFull { CONST_FULL }
pub fn full_size_of() -> usize { core::mem::size_of::<RangeFull>() }
"#;
    let fixture = Capture::new(source);
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(
        out.status.success(),
        "inclusive/full ranges should capture cleanly:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let manifest = fixture.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2);
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("Trusted.MirAst.MirTy.struct_"), "{lean}");
    compile_captured_lean_if_trusted_sources_present(&fixture.output.join("Captured.lean"));
}

/// Non-owned-data range index types (references, raw pointers, layout-less
/// primitive tuples, and `usize` ranges) must fail closed.
#[test]
fn profile_v2_refuses_non_owned_range_index_types() {
    for (name, source, needle) in [
        (
            "range-shared-ref",
            &b"pub fn selected<'a>(r: core::ops::Range<&'a u64>) -> u64 { *r.start }\n"[..],
            "unsupported range index type",
        ),
        (
            "range-to-shared-ref",
            &b"pub fn selected<'a>(r: core::ops::RangeTo<&'a u64>) -> u64 { *r.end }\n"[..],
            "unsupported range index type",
        ),
        (
            "range-from-shared-ref",
            &b"pub fn selected<'a>(r: core::ops::RangeFrom<&'a u64>) -> u64 { *r.start }\n"[..],
            "unsupported range index type",
        ),
        (
            "range-mut-ref",
            &b"pub fn selected<'a>(r: core::ops::Range<&'a mut u64>) -> u64 { *r.start }\n"[..],
            "unsupported range index type",
        ),
        (
            "range-raw-ptr",
            &b"pub fn selected(r: core::ops::Range<*const u64>) -> *const u64 { r.start }\n"[..],
            "unsupported range index type",
        ),
        (
            "range-option-ref",
            &b"pub fn selected<'a>(r: core::ops::Range<Option<&'a u64>>) -> bool { r.start.is_some() }\n"[..],
            "unsupported range index type",
        ),
        (
            "range-overflow-pair-tuple",
            &b"pub fn selected(r: core::ops::Range<(u8, bool)>) -> u8 { r.start.0 }\n"[..],
            "unsupported range index type",
        ),
        (
            "range-of-usize-range",
            &b"pub fn selected(r: core::ops::Range<core::ops::Range<usize>>) -> usize { r.start.start }\n"[..],
            "unsupported range index type",
        ),
        (
            "range-of-usize-range-from",
            &b"pub fn selected(r: core::ops::Range<core::ops::RangeFrom<usize>>) -> usize { r.start.start }\n"[..],
            "unsupported range index type",
        ),
    ] {
        let fixture = Capture::new(source);
        let out = fixture.selected_command().output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        let failure = status(&out);
        assert!(failure.to_string().contains(needle), "{name}: {failure}");
    }
}

/// Interior-mutable or uninhabited range index types, open recursive back
/// edges inside synthetic range structs, `RangeInclusive`, local spoof
/// structs, and non-struct / heap-owning range `const` items must fail closed.
#[test]
fn profile_v2_refuses_uninhabited_recursive_spoofed_and_const_ranges() {
    for (name, source, needle) in [
        (
            "range-cell-not-freeze",
            &b"pub fn selected(r: core::ops::Range<core::cell::Cell<u64>>) -> u64 { r.start.get() }\n"[..],
            "unsupported type",
        ),
        (
            "range-infallible-uninhabited",
            &b"pub fn selected(r: core::ops::Range<core::convert::Infallible>) { match r.start {} }\n"[..],
            "uninhabited structs are unsupported",
        ),
        (
            "range-open-recursive-back-edge",
            &b"pub struct Node { pub next: Option<Box<Node>>, pub r: core::ops::Range<Box<Node>> }\n\
               pub fn selected(n: &Node) -> bool { n.next.is_some() }\n"[..],
            "recursive occurrence inside synthetic struct",
        ),
        (
            "range-inclusive-start-unmodeled-call",
            &b"pub fn selected(r: core::ops::RangeInclusive<u64>) -> u64 { *r.start() }\n"[..],
            "unsupported core/alloc call",
        ),
        (
            "range-inclusive-shared-ref-idx",
            &b"pub fn selected<'a>(r: core::ops::RangeInclusive<&'a u64>) -> core::ops::RangeInclusive<&'a u64> { r }\n"[..],
            "unsupported range index type",
        ),
        (
            "range-inclusive-infallible-uninhabited",
            &b"pub fn selected(r: core::ops::RangeInclusive<core::convert::Infallible>) -> core::ops::RangeInclusive<core::convert::Infallible> { r }\n"[..],
            "uninhabited structs are unsupported",
        ),
        (
            "local-spoof-range-u64",
            &b"pub mod core {\n\
                   pub mod ops {\n\
                       pub mod range {\n\
                           pub struct Range<T> { pub start: T, pub end: T }\n\
                       }\n\
                   }\n\
               }\n\
               pub fn selected(r: crate::core::ops::range::Range<u64>) -> u64 { r.start }\n"[..],
            "external crate shadowing",
        ),
    ] {
        let fixture = Capture::new(source);
        let out = fixture.selected_command().output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        let failure = status(&out);
        assert!(failure.to_string().contains(needle), "{name}: {failure}");
    }

    // Crate-scope `const` items of `Range<usize>` (kept on `MirTy.range`) and
    // heap-owning `Range<Vec<u8>>` must remain refused.
    for (name, source, needle) in [
        (
            "const-range-usize",
            &b"const R: core::ops::Range<usize> = 0..1;\n\
               pub fn selected() -> usize { R.end }\n"[..],
            "unsupported constant type",
        ),
        (
            "const-range-vec",
            &b"const R: core::ops::Range<Vec<u8>> = Vec::new()..Vec::new();\n\
               pub fn selected() -> usize { R.start.len() }\n"[..],
            "unsupported constant type",
        ),
    ] {
        let fixture = Capture::new(source);
        let out = fixture.command().arg("--scope=crate").output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        let failure = status(&out);
        assert!(failure.to_string().contains(needle), "{name}: {failure}");
    }
}

#[test]
fn captures_be_ne_bytes_zeroed_size_of_val_str_as_bytes_ptr_cast_and_mut_opt_enum() {
    let src = br#"
#[derive(Clone, Copy)]
#[repr(u8)]
pub enum Order {
    Less = 0,
    Equal = 1,
    Greater = 2,
}

#[derive(Clone, Copy)]
pub struct Pair {
    pub a: u8,
    pub b: u32,
}

#[derive(Clone, Copy)]
pub struct UnitTag;

#[derive(Clone, Copy)]
pub enum ZstAdt {
    A(()),
}

pub fn int_bytes_roundtrip(x: u32, b: [u8; 4]) -> (u32, [u8; 4], [u8; 4], u32) {
    (
        u32::from_be_bytes(x.to_be_bytes()),
        x.to_be_bytes(),
        x.to_ne_bytes(),
        u32::from_ne_bytes(b),
    )
}

pub unsafe fn mem_zeroed_ops() -> (u32, Pair, *const u8) {
    unsafe {
        (
            core::mem::zeroed::<u32>(),
            core::mem::zeroed::<Pair>(),
            core::mem::zeroed::<*const u8>(),
        )
    }
}

pub fn size_of_val_and_str(s: &str, xs: &[u16], p: &Pair) -> (usize, usize, usize, usize) {
    (
        core::mem::size_of_val(s),
        core::mem::size_of_val(xs),
        core::mem::size_of_val(p),
        s.as_bytes().len(),
    )
}

pub fn ptr_cast_ops(p: *const [u16], q: *mut u32) -> (*const u8, *mut u8) {
    (p.cast::<u8>(), q.cast::<u8>())
}

pub fn mut_opt_enum_and_zst_copy(
    p: *mut Option<Order>,
    t: UnitTag,
    z: ZstAdt,
) -> (*mut Option<Order>, UnitTag, ZstAdt) {
    (p.cast::<Option<Order>>(), t, z)
}
"#;
    let cap = Capture::new(src);
    let out = cap
        .command()
        .args([
            "--select=int_bytes_roundtrip",
            "--select=mem_zeroed_ops",
            "--select=size_of_val_and_str",
            "--select=ptr_cast_ops",
            "--select=mut_opt_enum_and_zst_copy",
        ])
        .output()
        .unwrap();
    assert!(out.status.success(), "capture failed:\n{}\n{}", stdout(&out), stderr(&out));
    let manifest = cap.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2, "{manifest}");
    let lean_path = cap.output.join("Captured.lean");
    let lean = std::fs::read_to_string(&lean_path).unwrap();
    for needle in [
        "CoreCallOp.intToBeBytes",
        "CoreCallOp.intFromBeBytes",
        "CoreCallOp.intToNeBytes",
        "CoreCallOp.intFromNeBytes",
        "CoreCallOp.memZeroed",
        "CoreCallOp.memSizeOfVal",
        "CoreCallOp.strAsBytes",
        "CoreCallOp.ptrCast",
    ] {
        assert!(lean.contains(needle), "missing {needle} in:\n{lean}");
    }
    compile_captured_lean_if_trusted_sources_present(&lean_path);
}

#[test]
fn refuses_unsupported_mem_zeroed_types() {
    for (name, source, expected_reason) in [
        (
            "zeroed-ref-tuple",
            "pub unsafe fn selected() -> (&'static u8, u16) { unsafe { core::mem::zeroed::<(&'static u8, u16)>() } }\n",
            "lacks v2 layout",
        ),
        (
            "zeroed-vec",
            "pub unsafe fn selected() -> Vec<u8> { unsafe { core::mem::zeroed::<Vec<u8>>() } }\n",
            "unsupported core::mem::zeroed type",
        ),
    ] {
        let fixture = Capture::new(source.as_bytes());
        let output = fixture.selected_command().output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(failure.to_string().contains(expected_reason), "{name}: {failure}");
    }
}

/// Profile v3 Tree Borrows (`--experimental-tree-borrows`) captures
/// `<[T]>::{as_ptr, as_mut_ptr}`, `core::slice::from_raw_parts`, and
/// `core::slice::from_raw_parts_mut`, including verbatim `zerocopy`
/// first-customer patterns (`<&mut [u8] as SplitByteSlice>::split_at_unchecked`
/// and `util::copy_unchecked`), while default Profile v2 stays fail-closed on
/// mixed reference/raw-pointer bodies.
#[test]
fn captures_slice_as_ptr_and_from_raw_parts_under_tree_borrows_v3() {
    let src = br#"
#[repr(C)]
#[derive(Copy, Clone)]
pub struct Pair {
    pub a: u32,
    pub b: u32,
}

pub unsafe fn zc_split_at_unchecked(s: &mut [u8], mid: usize) -> (&mut [u8], &mut [u8]) {
    let l_ptr = s.as_mut_ptr();
    let r_ptr = unsafe { l_ptr.add(mid) };
    let l_len = mid;
    let r_len = unsafe { s.len().unchecked_sub(mid) };
    unsafe {
        (
            core::slice::from_raw_parts_mut(l_ptr, l_len),
            core::slice::from_raw_parts_mut(r_ptr, r_len),
        )
    }
}

pub unsafe fn zc_copy_unchecked(src: &[u8], dst: &mut [u8]) {
    unsafe {
        core::ptr::copy_nonoverlapping(src.as_ptr(), dst.as_mut_ptr(), src.len());
    }
}

pub unsafe fn slice_roundtrip_pair(s: &[Pair]) -> &[Pair] {
    let p = s.as_ptr();
    unsafe { core::slice::from_raw_parts(p, s.len()) }
}

pub unsafe fn slice_roundtrip_zst(s: &[()]) -> &[()] {
    let p = s.as_ptr();
    unsafe { core::slice::from_raw_parts(p, s.len()) }
}
"#;
    let cap = Capture::new(src);
    let out = cap
        .command()
        .args([
            "--experimental-tree-borrows",
            "--select=zc_split_at_unchecked",
            "--select=zc_copy_unchecked",
            "--select=slice_roundtrip_pair",
            "--select=slice_roundtrip_zst",
        ])
        .output()
        .unwrap();
    assert!(out.status.success(), "capture failed:\n{}\n{}", stdout(&out), stderr(&out));
    let manifest = cap.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 3, "{manifest}");
    let lean_path = cap.output.join("Captured.lean");
    let lean = std::fs::read_to_string(&lean_path).unwrap();
    for needle in [
        "CoreCallOp.sliceAsPtr",
        "CoreCallOp.sliceAsMutPtr",
        "CoreCallOp.sliceFromRawParts",
        "CoreCallOp.sliceFromRawPartsMut",
        "CoreCallOp.ptrCopyNonoverlapping",
    ] {
        assert!(lean.contains(needle), "missing {needle} in:\n{lean}");
    }
    compile_captured_lean_if_trusted_sources_present(&lean_path);

    // Default Profile v2 without `--experimental-tree-borrows` still refuses
    // mixed reference + raw-pointer bodies.
    let v2_cap = Capture::new(src);
    let v2_out = v2_cap.command().arg("--select=zc_split_at_unchecked").output().unwrap();
    assert_eq!(v2_out.status.code(), Some(1), "{v2_out:?}");
    let failure = status(&v2_out);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    assert!(failure.to_string().contains("mixes reference and raw-pointer locals"), "{failure}");
}

/// Unsupported slice element types (heap handles or references) must fail
/// closed even under `--experimental-tree-borrows`.
#[test]
fn refuses_unsupported_slice_raw_parts_element_types_in_v3() {
    for (name, source) in [
        ("as-ptr-vec-elem", "pub fn selected(s: &[Vec<u8>]) -> *const Vec<u8> { s.as_ptr() }\n"),
        (
            "from-raw-parts-ref-elem",
            "pub unsafe fn selected<'a>(p: *const &'a u8, n: usize) -> &'a [&'a u8] { unsafe { core::slice::from_raw_parts(p, n) } }\n",
        ),
    ] {
        let cap = Capture::new(source.as_bytes());
        let out = cap
            .command()
            .args(["--experimental-tree-borrows", "--select=selected"])
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        let failure = status(&out);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
    }
}

/// Verbatim `zerocopy` mixed reference + raw-pointer targets
/// (`<&mut [u8] as SplitByteSlice>::split_at_unchecked` and
/// `util::copy_unchecked` with `#[inline(always)]` + `debug_assert!`) and
/// mixed pointer-arithmetic bodies (`byte_add` / `offset`) capture cleanly
/// under `--experimental-tree-borrows --panic=abort`, while mixing `Vec`/`Box`
/// heap handles with raw pointers stays fail-closed even in Profile v3.
#[test]
fn captures_verbatim_zerocopy_mixed_ref_raw_ptr_patterns_in_v3() {
    let src = br#"
pub unsafe trait SplitByteSlice: Sized {
    unsafe fn split_at_unchecked(self, mid: usize) -> (Self, Self);
}

unsafe impl SplitByteSlice for &mut [u8] {
    #[inline]
    unsafe fn split_at_unchecked(self, mid: usize) -> (Self, Self) {
        use core::slice::from_raw_parts_mut;
        let l_ptr = self.as_mut_ptr();
        let r_ptr = unsafe { l_ptr.add(mid) };
        let l_len = mid;
        let r_len = unsafe { self.len().unchecked_sub(mid) };
        unsafe {
            (
                from_raw_parts_mut(l_ptr, l_len),
                from_raw_parts_mut(r_ptr, r_len),
            )
        }
    }
}

#[allow(dead_code)]
#[inline(always)]
pub(crate) unsafe fn copy_unchecked(src: &[u8], dst: &mut [u8]) {
    debug_assert!(src.len() <= dst.len());
    unsafe {
        core::ptr::copy_nonoverlapping(src.as_ptr(), dst.as_mut_ptr(), src.len());
    }
}

pub unsafe fn mixed_ptr_byte_add_and_offset(s: &mut [u8], mid: usize) -> &mut [u8] {
    let p = s.as_mut_ptr();
    let q = unsafe { p.byte_add(mid) };
    let r = unsafe { q.offset(0) };
    unsafe { core::slice::from_raw_parts_mut(r, s.len().unchecked_sub(mid)) }
}
"#;
    let cap = Capture::new(src);
    let out = cap
        .command()
        .args([
            "--experimental-tree-borrows",
            "--panic=abort",
            "--select=<&mut [u8] as SplitByteSlice>::split_at_unchecked",
            "--select=copy_unchecked",
            "--select=mixed_ptr_byte_add_and_offset",
        ])
        .output()
        .unwrap();
    assert!(out.status.success(), "capture failed:\n{}\n{}", stdout(&out), stderr(&out));
    let manifest = cap.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 3, "{manifest}");
    let lean_path = cap.output.join("Captured.lean");
    let lean = std::fs::read_to_string(&lean_path).unwrap();
    for needle in [
        "CoreCallOp.sliceAsPtr",
        "CoreCallOp.sliceAsMutPtr",
        "CoreCallOp.sliceFromRawPartsMut",
        "CoreCallOp.ptrAdd",
        "CoreCallOp.ptrByteAdd",
        "CoreCallOp.ptrOffset",
        "CoreCallOp.ptrCopyNonoverlapping",
        "CoreCallOp.panicAbort",
    ] {
        assert!(lean.contains(needle), "missing {needle} in:\n{lean}");
    }
    compile_captured_lean_if_trusted_sources_present(&lean_path);

    // Profile v3 Tree Borrows must still refuse mixing `Vec`/`Box` heap
    // handles with non-fake raw-pointer locals.
    for (name, bad_src) in [
        (
            "vec-plus-raw-ptr",
            "pub fn selected(v: Vec<u8>, p: *const u8) -> (usize, *const u8) { (v.len(), p) }\n",
        ),
        (
            "box-plus-raw-ptr",
            "pub fn selected(b: Box<u8>, p: *const u8) -> (u8, *const u8) { (*b, p) }\n",
        ),
    ] {
        let bad_cap = Capture::new(bad_src.as_bytes());
        let bad_out = bad_cap
            .command()
            .args([
                "--experimental-tree-borrows",
                "--panic=abort",
                "--select=selected",
            ])
            .output()
            .unwrap();
        assert_eq!(bad_out.status.code(), Some(1), "{name}: {bad_out:?}");
        let failure = status(&bad_out);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(
            failure.to_string().contains("mixes Vec/Box heap-handle and raw-pointer locals"),
            "{name}: {failure}"
        );
    }
}

#[test]
fn profile_v2_captures_subslice_projections() {
    let src = br#"
        pub fn slice_mid_len(s: &[u8]) -> usize {
            match s {
                [_, m @ .., _] => m.len(),
                _ => 0,
            }
        }

        pub fn slice_mut_subslice(s: &mut [u8]) -> usize {
            match s {
                [_, m @ .., _] => {
                    if !m.is_empty() {
                        m[0] = 7;
                    }
                    m.len()
                }
                _ => 0,
            }
        }

        pub fn slice_nested_subslice(s: &[u8]) -> &[u8] {
            match s {
                [_, mid @ .., _] => match mid {
                    [_, inner @ ..] => inner,
                    _ => &[],
                },
                _ => &[],
            }
        }

        pub fn array_subslice_val(a: [u8; 5]) -> [u8; 3] {
            let [_, mid @ .., _] = a;
            mid
        }

        pub fn array_subslice_ref(a: &[u8; 5]) -> &[u8; 3] {
            let [_, mid @ .., _] = a;
            mid
        }

        pub fn array_subslice_mut(a: &mut [u8; 5]) -> &mut [u8; 3] {
            let [_, mid @ .., _] = a;
            mid
        }

        pub fn array_empty_subslice(a: &[u8; 3]) -> &[u8; 0] {
            let [_, _, _, rest @ ..] = a;
            rest
        }
    "#;
    let cap = Capture::new(src);
    let out = cap
        .command()
        .args([
            "--panic=abort",
            "--select=slice_mid_len",
            "--select=slice_mut_subslice",
            "--select=slice_nested_subslice",
            "--select=array_subslice_val",
            "--select=array_subslice_ref",
            "--select=array_subslice_mut",
            "--select=array_empty_subslice",
        ])
        .output()
        .unwrap();
    assert!(out.status.success(), "capture failed:\n{}\n{}", stdout(&out), stderr(&out));
    let manifest = cap.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2, "{manifest}");
    let cap_json = std::fs::read_to_string(cap.output.join("capture.json")).unwrap();
    assert!(cap_json.contains("\"kind\": \"subslice\""), "{cap_json}");
    let lean_path = cap.output.join("Captured.lean");
    let lean = std::fs::read_to_string(&lean_path).unwrap();
    assert!(lean.contains("Trusted.MirAst.ProjectionElem.subslice"), "{lean}");
    compile_captured_lean_if_trusted_sources_present(&lean_path);
}

#[test]
fn checked_slice_calls_refuse_non_integer_tree_borrows_elements() {
    let fixture = Capture::new(
        br#"pub fn selected(dst: &mut [bool], src: &[bool]) { dst.copy_from_slice(src) }"#,
    );
    let out = fixture
        .command()
        .args(["--experimental-tree-borrows", "--select=selected"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    assert!(stdout(&out).contains("expected an integer slice in Tree Borrows"), "{out:?}");
    fixture.assert_no_capture_artifacts();
}

#[test]
fn maps_byte_bounds_only_with_the_checked_vec_view() {
    let src = br#"
        use std::ops::Bound;
        pub fn view(b: &Bound<Vec<u8>>) -> Bound<&[u8]> {
            b.as_ref().map(Vec::as_slice)
        }
        pub fn custom(b: &Bound<Vec<u8>>) -> Bound<&[u8]> {
            fn fake(_: &Vec<u8>) -> &[u8] { &[] }
            b.as_ref().map(fake)
        }
        pub fn indirect(b: &Bound<Vec<u8>>, f: fn(&Vec<u8>) -> &[u8]) -> Bound<&[u8]> {
            b.as_ref().map(f)
        }
        pub fn wrong(b: &Bound<Vec<u16>>) -> Bound<&[u16]> {
            b.as_ref().map(Vec::as_slice)
        }
    "#;
    for flags in [&[][..], &["--experimental-tree-borrows"][..]] {
        let fixture = Capture::new(src);
        let out = fixture
            .command()
            .args(flags)
            .args(["--panic=abort", "--select=view"])
            .output()
            .unwrap();
        assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
        let lean = fixture.lean_source();
        assert_eq!(lean.matches("CoreCallOp.boundMapBytes").count(), 1);
        assert_eq!(lean.matches("CoreCallOp.boundAsRef").count(), 1);
        for (name, reason) in [
            ("custom", "expected Vec::as_slice as the Bound::map mapper"),
            ("indirect", "expected a constant function item for Bound::map"),
            ("wrong", "outside the Profile v2 owned data fragment"),
        ] {
            let fixture = Capture::new(src);
            let out = fixture
                .command()
                .args(flags)
                .args(["--panic=abort", "--select", name])
                .output()
                .unwrap();
            assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
            assert_eq!(status(&out)["status"], "unsupported", "{name}: {out:?}");
            assert!(stdout(&out).contains(reason), "{name}: {out:?}");
            fixture.assert_no_capture_artifacts();
        }
    }
}

#[test]
fn encodes_borrowed_range_bounds_with_a_captured_mapper() {
    let src = br#"
        use std::borrow::Borrow;
        use std::ops::{Bound, Range, RangeBounds, RangeFull};

        pub fn words(x: &Range<u64>) -> (Bound<Vec<u8>>, Bound<Vec<u8>>) {
            let f = |k: &u64| Borrow::<u64>::borrow(k).to_le_bytes().as_ref().to_vec();
            (x.start_bound().map(f), x.end_bound().map(f))
        }
        pub fn bytes(x: &Range<&[u8]>) -> Bound<Vec<u8>> {
            let f = |k: &&[u8]| Borrow::<&[u8]>::borrow(k).to_vec();
            x.end_bound().map(f)
        }
        pub fn full(r: &RangeFull) -> Bound<Vec<u8>> {
            let f = |k: &u64| k.to_le_bytes().as_ref().to_vec();
            RangeBounds::<u64>::start_bound(r).map(f)
        }
    "#;
    for flags in [&[][..], &["--experimental-tree-borrows"][..]] {
        for (name, count, op) in [
            ("words", 2, "rangeKeyBound"),
            ("bytes", 1, "rangeKeyBound"),
            ("full", 1, "rangeFullBound"),
        ] {
            let fixture = Capture::new(src);
            let out = fixture
                .command()
                .args(flags)
                .args(["--panic=abort", "--select", name])
                .output()
                .unwrap();
            assert!(out.status.success(), "{name} {flags:?}: {} {}", stdout(&out), stderr(&out));
            let lean = fixture.lean_source();
            assert_eq!(lean.matches(&format!("CoreCallOp.{op}")).count(), count);
            assert_eq!(lean.matches("CallVia.boundMap").count(), count);
            assert_eq!(lean.matches("CoreCallOp.borrowKey").count(), usize::from(name != "full"));
            assert!(!lean.contains("CoreCallOp.boundMapBytes"));
        }
    }
}

#[test]
fn rejects_nonempty_bound_mappers_and_unmodeled_keys() {
    let src = br#"
        use std::ops::{Bound, Range, RangeBounds};
        pub fn capture(r: &Range<u64>, add: u64) -> Bound<Vec<u8>> {
            let f = |k: &u64| (*k + add).to_le_bytes().as_ref().to_vec();
            r.start_bound().map(f)
        }
        pub fn wrong_result(r: &Range<u64>) -> Bound<u64> {
            let f = |k: &u64| *k;
            r.start_bound().map(f)
        }
        pub fn signed(r: &Range<i64>) -> bool {
            matches!(r.start_bound(), Bound::Unbounded)
        }
    "#;
    for flags in [&[][..], &["--experimental-tree-borrows"][..]] {
        for name in ["capture", "wrong_result", "signed"] {
            let fixture = Capture::new(src);
            let out = fixture
                .command()
                .args(flags)
                .args(["--panic=abort", "--select", name])
                .output()
                .unwrap();
            assert_eq!(out.status.code(), Some(1), "{name} {flags:?}: {out:?}");
            let failure = status(&out);
            assert_eq!(failure["status"], "unsupported", "{name} {flags:?}: {failure}");
            let reason = if name == "signed" {
                "outside the Profile v2 owned data fragment"
            } else {
                "closure value escapes"
            };
            assert!(stdout(&out).contains(reason), "{name}: {failure}");
            fixture.assert_no_capture_artifacts();
        }
    }
}

#[test]
fn tb_constructs_only_the_live_variant_of_a_page_guard() {
    let src = br#"
        #![allow(dead_code)]
        use std::{marker::PhantomData, ops::Range, sync::{Arc, Mutex}};
        pub struct Page { bytes: Arc<[u8]>, index: usize }
        pub struct Mutable { lock: Arc<Mutex<Vec<u8>>>, bytes: Arc<[u8]> }
        pub enum Storage {
            Immutable(Page),
            Mutable(Mutable),
            Owned(Vec<u8>),
            Raw(Arc<[u8]>),
        }
        pub enum End { Idle, Remove { offset: usize, width: Option<usize> } }
        pub struct View {
            page: Storage,
            start: usize,
            len: usize,
            end: End,
            marker: PhantomData<u64>,
        }
        impl Drop for View {
            fn drop(&mut self) {}
        }
        pub fn pack(p: Page, r: Range<usize>) -> View {
            View {
                page: Storage::Immutable(p),
                start: r.start,
                len: r.len(),
                end: End::Idle,
                marker: PhantomData,
            }
        }

        pub fn forward(p: Page, r: Range<usize>) -> View { pack(p, r) }
        pub fn pass(v: View) -> View { v }
        pub fn mutable(p: Mutable) -> Storage { Storage::Mutable(p) }
        pub fn owned(p: Vec<u8>) -> Storage { Storage::Owned(p) }
        pub fn raw(p: Arc<[u8]>) -> Storage { Storage::Raw(p) }
        pub fn unpack(s: Storage) -> bool { matches!(s, Storage::Immutable(_)) }
        pub fn inspect(v: &View) -> bool { matches!(&v.page, Storage::Owned(_)) }
        pub fn discard(v: View) { drop(v) }
        pub unsafe fn unsafe_pack(p: Page, r: Range<usize>) -> View {
            View {
                page: Storage::Immutable(p),
                start: r.start,
                len: r.len(),
                end: End::Idle,
                marker: PhantomData,
            }
        }
    "#;
    let fixture = Capture::new(src);
    let out = fixture
        .command()
        .args(["--panic=abort", "--experimental-tree-borrows", "--select=pack"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    assert!(fixture.lean_source().contains("CoreCallOp.rangeLen"));
    for name in [
        "forward", "pass", "mutable", "owned", "raw", "unpack", "inspect", "discard",
        "unsafe_pack", "pack",
    ] {
        let fixture = Capture::new(src);
        let mut cmd = fixture.command();
        if name != "pack" {
            cmd.arg("--experimental-tree-borrows");
        }
        let out = cmd.args(["--panic=abort", "--select", name]).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        assert_eq!(status(&out)["status"], "unsupported", "{name}: {out:?}");
        fixture.assert_no_capture_artifacts();
    }
}
