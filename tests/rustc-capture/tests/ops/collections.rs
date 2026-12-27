// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `alloc::collections::BTreeSet`, which capture translates to a stand-in for
//! its representation (`Trusted.MirSemantics.CollectionContracts`), and the
//! collections and shared types that it refuses.

use serde_json::json;

use crate::{
    common::*,
    targets::{capture_with_core, captured_for},
};

const BTREE_SET: &str = "alloc::collections::BTreeSet";

#[test]
fn captures_btree_set_operations_and_names_the_modeled_type() {
    let u32_ty = json!({"kind": "int", "width": "i32", "signed": false});
    for (body, op) in [
        ("() -> BTreeSet<u32> { BTreeSet::new() }", "new"),
        ("(s: &BTreeSet<u32>) -> usize { s.len() }", "len"),
        ("(s: &BTreeSet<u32>, k: u32) -> bool { s.contains(&k) }", "contains"),
        ("(s: &mut BTreeSet<u32>, k: u32) -> bool { s.insert(k) }", "insert"),
    ] {
        let source = format!("use std::collections::BTreeSet;\npub fn selected{body}");
        let fixture = Capture::new(source.as_bytes());
        let out = fixture.selected_command().arg("--panic=abort").output().unwrap();
        assert!(out.status.success(), "{source}\n{}", stdout(&out));
        let manifest = fixture.manifest();
        let op = json!({"kind": "btree_set", "op": {"kind": op, "elem": u32_ty}});
        assert_eq!(core_calls(&manifest), [op], "{source}");
        assert_eq!(manifest["configuration"]["modeled_library_types"], json!([BTREE_SET]));
    }
}

/// The manifest names the type wherever a body mentions it, and only then.
#[test]
fn the_manifest_names_modeled_types_that_are_only_moved_or_stored() {
    let modeled = |source: &str| {
        let fixture = Capture::new(source.as_bytes());
        let out = fixture.selected_command().arg("--panic=abort").output().unwrap();
        assert!(out.status.success(), "{source}\n{}", stdout(&out));
        fixture.manifest()["configuration"]["modeled_library_types"].clone()
    };
    for source in [
        "use std::collections::BTreeSet;\n\
         pub fn selected(s: BTreeSet<u32>) -> BTreeSet<u32> { s }",
        "use std::collections::BTreeSet;\n\
         pub struct Decoder { pub seen: Vec<BTreeSet<u32>>, pub n: usize }\n\
         pub fn selected(d: &Decoder) -> usize { d.n }",
    ] {
        assert_eq!(modeled(source), json!([BTREE_SET]), "{source}");
    }
    // A type of the same shape and name is not `alloc`'s.
    let source = "pub struct BTreeSet { pub elems: Vec<u32> }\n\
                  pub fn selected(s: &BTreeSet) -> usize { s.elems.len() }";
    assert_eq!(modeled(source), json!(null));
}

/// Clones and comparisons of a set only combine those of its elements.
#[test]
fn captures_derives_on_btree_set_fields() {
    let fixture = Capture::new(
        b"use std::collections::BTreeSet;\n\
          #[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]\n\
          pub struct Seen { pub ids: BTreeSet<u32>, pub n: usize }\n",
    );
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "{}", stdout(&out));
    let kinds: Vec<_> = core_calls(&fixture.manifest())
        .into_iter()
        .filter(|op| op["kind"] == "structural")
        .map(|op| (op["op"]["kind"].clone(), op["op"]["ty"]["kind"].clone()))
        .collect();
    for kind in ["clone", "eq", "cmp"] {
        assert!(kinds.contains(&(json!(kind), json!("struct"))), "{kind}: {kinds:?}");
    }
}

/// A set clones its elements one by one, while a `Vec` copies the bytes of
/// these.
#[test]
fn a_set_clones_its_elements_one_by_one() {
    let clone = |ty: &str| {
        format!(
            "use std::collections::BTreeSet;\n\
             pub fn selected(s: &{ty}) -> {ty} {{ s.clone() }}"
        )
    };
    for (ty, copies) in [
        ("BTreeSet<(u32, u8)>", false),
        ("Vec<(u32, u8)>", true),
        // Both ways give the same bytes.
        ("(BTreeSet<u32>, Vec<(u32, u8)>)", true),
    ] {
        let ops = selected_core_calls(&clone(ty));
        assert_eq!(ops[0]["op"]["copies"], copies, "{ty}: {ops:?}");
    }
    assert_selected_refused(
        &clone("(BTreeSet<(u32, u8)>, Vec<(u32, u8)>)"),
        "the library clones some elements by copying their bytes and others one by one",
    );
}

/// The contracts compare elements part by part, by the impl for the element
/// type itself.
#[test]
fn refuses_btree_set_elements_with_another_order() {
    let hand_written = "#[derive(PartialEq, Eq, PartialOrd)]\n\
                        pub struct K(pub u32);\n\
                        impl Ord for K { fn cmp(&self, _: &K) -> core::cmp::Ordering {\n\
                            core::cmp::Ordering::Less\n\
                        } }\n";
    for body in [
        "(s: &BTreeSet<K>, k: &K) -> bool { s.contains(k) }",
        "(s: &mut BTreeSet<K>, k: K) -> bool { s.insert(k) }",
        "() -> BTreeSet<K> { BTreeSet::new() }",
    ] {
        assert_selected_refused(
            &format!("use std::collections::BTreeSet;\n{hand_written}pub fn selected{body}"),
            "the `Ord` impl of `K` is not derived",
        );
    }
    for (derives, body, needle) in [
        (
            "#[derive(Eq, PartialOrd, Ord)]\n\
             pub struct K(pub u32);\n\
             impl PartialEq for K { fn eq(&self, _: &K) -> bool { true } }\n",
            "(a: &BTreeSet<K>, b: &BTreeSet<K>) -> bool { a == b }",
            "the `PartialEq` impl of `K` is not derived",
        ),
        (
            "#[derive(PartialEq, Eq, PartialOrd, Ord)]\n\
             pub struct K(pub Vec<u8>);\n\
             impl Clone for K { fn clone(&self) -> K { K(Vec::new()) } }\n",
            "(a: &BTreeSet<K>) -> BTreeSet<K> { a.clone() }",
            "the `Clone` impl of `K` is not derived",
        ),
    ] {
        assert_selected_refused(
            &format!("use std::collections::BTreeSet;\n{derives}pub fn selected{body}"),
            needle,
        );
    }
    assert_selected_refused(
        "use std::collections::BTreeSet;\n\
         pub fn selected(s: &BTreeSet<Vec<u8>>, k: &[u8]) -> bool { s.contains(k) }",
        "of a borrowed form of",
    );
}

/// `insert` drops its argument if the set contains an equal element already.
/// The model would not run a hand-written `Drop` impl.
#[test]
fn refuses_btree_set_insert_of_elements_with_unmodeled_drop_glue() {
    let prelude = "use std::collections::BTreeSet;\n\
                   #[derive(PartialEq, Eq, PartialOrd, Ord)]\n\
                   pub struct D(pub u32);\n\
                   impl Drop for D {\n\
                       fn drop(&mut self) { unsafe { core::hint::unreachable_unchecked() } }\n\
                   }\n";
    for elem in ["D", "Option<D>", "Vec<D>"] {
        assert_selected_refused(
            &format!(
                "{prelude}pub fn selected(s: &mut BTreeSet<{elem}>, d: {elem}) -> bool {{\n\
                     s.insert(d)\n\
                 }}"
            ),
            "may drop a value of type",
        );
    }
    // `contains` drops nothing.
    let contains = "pub fn selected(s: &BTreeSet<D>, d: &D) -> bool { s.contains(d) }";
    assert_eq!(selected_core_calls(&format!("{prelude}{contains}"))[0]["op"]["kind"], "contains");
}

/// The model has no elements that refer to other memory.
#[test]
fn refuses_btree_sets_that_the_model_cannot_represent() {
    for elem in ["&'static u8", "*const u8"] {
        assert_selected_refused(
            &format!(
                "use std::collections::BTreeSet;\n\
                 pub fn selected(s: &BTreeSet<{elem}>) -> usize {{ s.len() }}"
            ),
            "unsupported element type",
        );
    }
}

/// A set next to other fields, and a function that reads the word in front of
/// `x`. That word is part of the set.
const NEIGHBOR: &str = "\
    use std::{cell::*, collections::BTreeSet, mem::*};\n\
    pub struct S { pub set: BTreeSet<u8>, pub x: u8, pub xs: [u8; 8] }\n\
    pub fn word_before(x: &u8) -> usize {\n\
        unsafe { (x as *const u8).wrapping_sub(8).cast::<usize>().read_unaligned() }\n\
    }\n\
    pub unsafe fn word_before_raw(x: *const u8) -> usize {\n\
        unsafe { x.wrapping_sub(8).cast::<usize>().read_unaligned() }\n\
    }\n";

/// The model does not represent a set as it is in memory, so it is sound only
/// if no body can read or write the bytes of one. These are the ways to do so,
/// each with the rule that closes it in sequential Profile v2. None may become
/// admitted for a set.
#[test]
fn no_sequential_body_reaches_the_bytes_of_a_btree_set() {
    let mixes = "body mixes reference and raw-pointer locals";
    let outside = "is outside the Profile v2 type fragment";
    for (body, needle) in [
        // Raw pointers to a neighbor of the set, from a reference to it.
        ("(s: &S) -> usize { word_before(&s.x) }", mixes),
        ("(s: &S) -> usize { unsafe { word_before_raw(&s.x) } }", mixes),
        ("(s: &S) -> usize { unsafe { word_before_raw(s.xs.as_ptr()) } }", mixes),
        // The body has no reference. It owns the set, which counts as one.
        ("(s: S) -> usize { unsafe { word_before_raw(&raw const s.x) } }", mixes),
        (
            "(mut s: S) -> usize {\n\
                 unsafe { (&raw mut s.x).wrapping_sub(8).write(0) };\n\
                 s.set.len()\n\
             }",
            mixes,
        ),
        // Raw pointers to the set itself.
        ("(s: &BTreeSet<u8>) -> usize { unsafe { *(&raw const *s).cast::<usize>() } }", outside),
        (
            "(s: BTreeSet<u8>) -> usize { unsafe { (&raw const s).cast::<usize>().read() } }",
            outside,
        ),
        ("(s: Box<S>) -> u8 { unsafe { (*Box::into_raw(s)).x } }", outside),
        // Casts and unions.
        (
            "(s: BTreeSet<u8>) -> [usize; 3] { unsafe { transmute(s) } }",
            "unsupported cast Transmute",
        ),
        (
            "(s: [usize; 3]) -> BTreeSet<u8> { unsafe { transmute(s) } }",
            "unsupported cast Transmute",
        ),
        (
            "(s: &BTreeSet<u8>) -> &[usize; 3] { unsafe { transmute(s) } }",
            "unsupported cast Transmute",
        ),
        ("(s: &BTreeSet<u8>) -> [usize; 3] { unsafe { transmute_copy(s) } }", "transmute_copy"),
        (
            "(s: BTreeSet<u8>) -> MaybeUninit<BTreeSet<u8>> { MaybeUninit::new(s) }",
            "MaybeUninit payload",
        ),
        (
            "(u: U) -> [usize; 3] { unsafe { u.words } }\n\
             pub union U { pub set: ManuallyDrop<BTreeSet<u8>>, pub words: [usize; 3] }",
            "union field 0",
        ),
        // The bytes of a constant are those of the real set.
        (
            "() -> S { E }\n\
             const E: S = S { set: BTreeSet::new(), x: 1, xs: [0; 8] };",
            "constant of a struct owning a heap buffer",
        ),
        (
            "() -> Option<BTreeSet<u8>> { E }\n\
             const E: Option<BTreeSet<u8>> = Some(BTreeSet::new());",
            "must select a heap-free owned variant",
        ),
        (
            "() -> usize { E.len() }\nstatic E: BTreeSet<u8> = BTreeSet::new();",
            "unsupported rodata",
        ),
    ] {
        assert_selected_refused(&format!("{NEIGHBOR}pub fn selected{body}"), needle);
    }
}

/// Raw pointers can be next to references under Tree Borrows and in concurrent
/// programs, so capture refuses the type there. The one exception is the same
/// as for every type without a model: under Tree Borrows, an argument can have
/// a field that the body does not use. Its bytes can then be anything.
#[test]
fn refuses_btree_sets_where_raw_pointers_reach_their_memory() {
    let cell = "pub struct C { pub cell: UnsafeCell<usize>, pub set: BTreeSet<u8> }";
    let unused = "pub fn selected(s: &S) -> usize { word_before(&s.x) }";
    let fixture = Capture::new(format!("{NEIGHBOR}{unused}").as_bytes());
    let command = || {
        let mut command = fixture.selected_command();
        command.arg("--panic=abort");
        command
    };
    let out = command().arg("--concurrent").output().unwrap();
    assert_refused(unused, &fixture, &out, "is unsupported in a concurrent program");
    let out = command().arg("--experimental-tree-borrows").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    assert!(!fixture.lean_source().contains("MirTy.vec"));
    for selected in [
        "pub fn selected(s: &S) -> usize { s.set.len() + word_before(&s.x) }",
        "pub fn selected(s: S) -> u8 { s.x }",
        "pub fn selected(s: BTreeSet<u8>) -> BTreeSet<u8> { s }",
        "pub fn selected(s: [BTreeSet<u8>; 1]) -> usize { s.len() }",
        "pub fn selected(s: &Vec<BTreeSet<u8>>) -> usize { s.len() }",
        "pub fn selected(c: &C) -> [usize; 4] { unsafe { c.cell.get().cast::<[_; 4]>().read() } }",
    ] {
        for (flag, place) in [
            ("--experimental-tree-borrows", "is unsupported under Tree Borrows"),
            ("--concurrent", "is unsupported in a concurrent program"),
        ] {
            let fixture = Capture::new(format!("{NEIGHBOR}{cell}\n{selected}").as_bytes());
            let out = fixture.selected_command().args(["--panic=abort", flag]).output().unwrap();
            assert_refused(selected, &fixture, &out, place);
        }
    }
}

/// Where pointers have fewer than 64 bits, the elements of a set can take more
/// than `isize::MAX` bytes. Those of its stand-in cannot.
#[test]
fn refuses_btree_sets_on_targets_with_narrow_pointers() {
    let source = "#![no_std]\n\
        extern crate alloc;\n\
        pub fn selected(s: &alloc::collections::BTreeSet<u8>) -> bool { s.contains(&1) }";
    for target in ["armv7-unknown-linux-gnueabihf", "i686-unknown-linux-gnu"] {
        let (fixture, output) = capture_with_core(target, source, &[]);
        let expected = "is unsupported on a target with 32-bit pointers";
        assert_refused(target, &fixture, &output, expected);
        assert_eq!(status(&output)["status"], "unsupported");
    }
    captured_for("aarch64-unknown-linux-gnu", source);
}

/// Foreign code would see the memory of the real set, on both sides of a call.
/// Sound Rust code does not look at it, so a Rust function may be assumed.
#[test]
fn refuses_btree_sets_in_foreign_signatures() {
    let foreign = "the model does not represent it as it is in memory";
    let fixture = Capture::new(
        b"#![allow(improper_ctypes_definitions)]\n\
          use std::collections::BTreeSet;\n\
          pub struct Seen { pub ids: BTreeSet<u8> }\n\
          #[unsafe(no_mangle)]\n\
          pub extern \"C\" fn selected(s: &Seen) -> usize { s.ids.len() }",
    );
    let out = fixture
        .selected_command()
        .args(["--panic=abort", "--allow-foreign-exports"])
        .output()
        .unwrap();
    assert_refused("export", &fixture, &out, foreign);
    // The second program mentions no set, so foreign code cannot get one.
    let uses_set = "pub fn selected(s: &BTreeSet<u8>) -> usize { s.len() }";
    let no_set = "pub fn selected(n: usize) -> usize { n }";
    for (abi, signature, rest, refused) in [
        ("C", "s: &BTreeSet<u8>", "", true),
        ("C", "s: &mut Seen", "", true),
        ("C", "s: Option<Box<<Seen as Pick>::Out>>", "", true),
        ("C", "f: extern \"C\" fn(u8)", uses_set, true),
        ("C", "f: extern \"C\" fn(u8)", no_set, false),
        ("C", "x: &dyn Num", uses_set, true),
        ("C", "x: &dyn Num", no_set, false),
        ("C", "f: &mut core::fmt::Formatter<'_>", uses_set, true),
        ("C", "f: &mut core::fmt::Formatter<'_>", no_set, false),
        ("C", "n: *const usize", uses_set, false),
        ("Rust", "s: &BTreeSet<u8>", "", false),
    ] {
        let fixture = Capture::new(
            format!(
                "#![allow(improper_ctypes)]\n\
                 use std::collections::BTreeSet;\n\
                 pub struct Seen {{ pub ids: BTreeSet<u8> }}\n\
                 pub trait Pick {{ type Out; }}\n\
                 impl Pick for Seen {{ type Out = BTreeSet<u8>; }}\n\
                 pub trait Num {{ fn n(&self) -> usize; }}\n\
                 impl Num for u8 {{ fn n(&self) -> usize {{ 1 }} }}\n\
                 unsafe extern \"{abi}\" {{ pub fn stub({signature}); }}\n{rest}"
            )
            .as_bytes(),
        );
        let out = fixture
            .command()
            .args(["--scope=crate", "--panic=abort", "--assume-stub=stub"])
            .output()
            .unwrap();
        if refused {
            assert_refused(signature, &fixture, &out, foreign);
        } else {
            assert!(out.status.success(), "{abi} {signature}: {}{}", stdout(&out), stderr(&out));
        }
    }
}

#[test]
fn refuses_unmodeled_collections_and_operations() {
    for (source, needle) in [
        (
            "use std::collections::BTreeSet;\n\
             pub fn selected(s: &mut BTreeSet<u32>, k: u32) -> bool { s.remove(&k) }",
            "unsupported core/alloc call `alloc::collections::btree::set::BTreeSet::<T, A>::remove`",
        ),
        (
            "pub fn selected(s: &std::collections::HashSet<u32>) -> usize { s.len() }",
            "unsupported type: std::collections::HashSet",
        ),
        (
            "pub fn selected(s: &std::collections::BTreeMap<u32, u32>) -> usize { s.len() }",
            "unsupported type: std::collections::BTreeMap",
        ),
        (
            "pub fn selected(s: &std::collections::VecDeque<u32>) -> usize { s.len() }",
            "unsupported deque element or layout: std::collections::VecDeque<u32",
        ),
        (
            "pub fn selected(s: &std::sync::Arc<u32>) -> u32 { **s }",
            "unsupported type: std::sync::Arc",
        ),
        (
            "pub fn selected(s: &std::sync::Mutex<u32>) -> bool { s.is_poisoned() }",
            "unsupported type: std::sync::Mutex",
        ),
    ] {
        assert_selected_refused(source, needle);
    }
}
