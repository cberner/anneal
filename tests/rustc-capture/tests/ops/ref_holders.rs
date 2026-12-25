// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Places that hold references: structs with reference and `Option<&T>`
//! fields, and references to them.

use crate::{common::*, targets::captured_with_core};

/// Structs with reference fields capture by value, behind `&self`, and behind
/// `&mut self`. An `Option<&T>` field has the null niche layout, so `Cursor`
/// takes 40 bytes, where tagged fields would take 64.
#[test]
fn captures_structs_that_hold_references() {
    let fixture = Capture::new(
        br#"
        pub struct Indexed<'a> { a: &'a [u64], i: usize }
        impl Indexed<'_> {
            pub fn cur(&self) -> u64 { self.a[self.i] }
            pub fn advance(&mut self) { self.i += 1; }
        }

        pub struct Cursor<'a> {
            pub words: Option<&'a [u64]>,
            pub one: Option<&'a u32>,
            pub name: Option<&'a str>,
        }
        impl<'a> Cursor<'a> {
            pub fn new(words: &'a [u64]) -> Self {
                Cursor { words: Some(words), one: None, name: None }
            }
            pub fn has(&self) -> bool { self.words.is_some() }
            pub fn has_none(&self) -> bool { self.words.is_none() }
            pub fn set(&mut self, one: &'a u32) { self.one = Some(one); }
            pub fn sum(&self) -> u64 {
                let first = match self.words { Some(w) if !w.is_empty() => w[0], _ => 0 };
                first ^ if let Some(one) = self.one { *one as u64 } else { 1 }
            }
            pub fn name_len(&self) -> usize {
                match self.name { Some(n) => n.as_bytes().len(), None => 0 }
            }
        }

        pub struct Slot<'a> { pub slot: Option<&'a mut u8>, pub bytes: &'a mut [u8] }
        impl Slot<'_> {
            pub fn fill(&mut self, v: u8) {
                if let Some(slot) = &mut self.slot { **slot = v; }
                if !self.bytes.is_empty() { self.bytes[0] = v; }
            }
        }
        "#,
    );
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fixture.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2);
    let mut structs = Vec::new();
    collect_structs(&manifest, &mut structs);
    for (size, fields) in
        [(24, &["ref", "int"][..]), (40, &["option"; 3]), (24, &["option", "ref"])]
    {
        assert!(
            structs.iter().any(|s| s["layout"]["size"] == size
                && s["fields"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|f| f["kind"].as_str().unwrap())
                    .eq(fields.iter().copied())),
            "no struct of {size} bytes with fields {fields:?}: {structs:?}"
        );
    }
    compile_captured_lean_if_trusted_sources_present(&fixture.output.join("Captured.lean"));
}

/// The entry checks follow references to any depth, so parameters and locals
/// may nest them and may write through the outer one.
#[test]
fn captures_nested_references_in_parameters_and_locals() {
    let fixture = Capture::new(
        br#"
        pub struct Holder<'a>(pub &'a u8);
        pub struct Nested<'a>(pub &'a &'a u8);

        pub fn shared(a: &&u32) -> u32 { **a }
        pub fn slice(s: &&[u8]) -> usize { s.len() }
        pub fn string(s: &&str) -> usize { (*s).as_bytes().len() }
        pub fn unique(p: &mut &mut u64) -> u64 { **p = 3; **p }
        pub fn retarget<'a>(p: &mut &'a u8, x: &'a u8) { *p = x; }
        pub fn holder(h: &Holder<'_>) -> u8 { *h.0 }
        pub fn nested(n: Nested<'_>) -> u8 { **n.0 }
        pub fn triple(a: &u32) -> u32 { let r: &&u32 = &a; let rr: &&&u32 = &r; ***rr }
        pub fn local(mut s: &[u8]) -> usize { let r: &mut &[u8] = &mut s; r.len() }
        "#,
    );
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    assert_eq!(fixture.manifest()["program"]["mir_profile_version"], 2);
}

/// Every model checks the key behind a `&Cow<[u8]>` or a `&Bound` itself, and
/// no function can store a reference there, so a function may return one.
#[test]
fn captures_returned_references_to_borrowed_keys() {
    let fixture = Capture::new(
        br#"
        use std::{borrow::Cow, ops::Bound};
        pub fn cow<'a>(c: &'a Cow<'a, [u8]>) -> &'a Cow<'a, [u8]> { c }
        pub fn slice<'a>(b: &'a Bound<&'a [u8]>) -> &'a Bound<&'a [u8]> { b }
        pub fn vec<'a>(b: &'a Bound<&'a Vec<u8>>) -> &'a Bound<&'a Vec<u8>> { b }
        pub fn option<'a>(c: &'a Cow<'a, [u8]>) -> Option<&'a Cow<'a, [u8]>> { Some(c) }
        pub fn tuple<'a>(c: &'a Cow<'a, [u8]>) -> (&'a Cow<'a, [u8]>, usize) { (c, 1) }
        "#,
    );
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    compile_captured_lean_if_trusted_sources_present(&fixture.output.join("Captured.lean"));
}

/// No `Copy` type holds a `&mut`, even if its marker names one, so a body may
/// copy it out from behind a shared reference, or out of a closure that holds
/// it.
#[test]
fn captures_copies_of_types_with_a_marker() {
    let mut source = String::from(
        "use core::marker::PhantomData;\n\
         #[derive(Clone, Copy)]\n\
         pub struct Plain<'a> { n: u32, marker: PhantomData<&'a mut u8> }\n\
         pub struct Generic<T> { n: u32, marker: PhantomData<T> }\n\
         impl<T> Clone for Generic<T> { fn clone(&self) -> Self { *self } }\n\
         impl<T> Copy for Generic<T> {}\n\
         pub struct Holder<'a> {\n\
             plain: Plain<'a>, generic: Generic<&'a mut u8>, marker: PhantomData<&'a mut u8>,\n\
         }\n\
         pub fn plain_part(t: &Plain<'_>) -> u32 { let own = *t; own.n }\n\
         pub fn plain_clone<'a>(t: &Plain<'a>) -> Plain<'a> { t.clone() }\n\
         pub fn generic_clone<'a>(t: &Generic<&'a mut u8>) -> Generic<&'a mut u8> { t.clone() }\n",
    );
    for (name, ty) in [
        ("plain", "Plain<'a>"),
        ("generic", "Generic<&'a mut u8>"),
        ("marker", "PhantomData<&'a mut u8>"),
    ] {
        source += &format!(
            "pub fn {name}_copy<'a>(t: &{ty}) -> {ty} {{ *t }}\n\
             pub fn {name}_field<'a>(h: &Holder<'a>) -> {ty} {{ h.{name} }}\n\
             pub fn {name}_closure<'a>(t: {ty}) -> {ty} {{ let f = move || t; f() }}\n"
        );
    }
    let fixture = Capture::new(source.as_bytes());
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
}

/// An `Option<&T>` in a local has bytes, so a body may borrow its payload.
#[test]
fn captures_a_borrowed_payload_of_an_optional_reference() {
    let fixture = Capture::new(
        b"pub fn f(x: Option<&u32>) -> u32 { match x { Some(ref v) => **v, None => 0 } }\n",
    );
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    assert_eq!(fixture.manifest()["program"]["mir_profile_version"], 2);
}

#[test]
fn refuses_reference_holders_outside_the_model() {
    for (name, args, source, expected) in [
        // The return check looks at the returned value and not behind it.
        (
            "returned-holder-behind-ref",
            &["--scope=crate"][..],
            &b"pub struct W<'a>(pub &'a u8);\n\
               pub fn f<'a>(w: &'a W<'a>) -> &'a W<'a> { w }\n"[..],
            "which Profile v2 does not admit in a return type",
        ),
        (
            "returned-struct-with-ref-to-holder",
            &["--scope=crate"],
            b"pub struct W<'a>(pub &'a &'a u8);\npub fn f<'a>(r: &'a &'a u8) -> W<'a> { W(r) }\n",
            "which Profile v2 does not admit in a return type",
        ),
        // Nothing checks what a stub does with references behind references.
        (
            "stub-parameter",
            &["--scope=crate", "--assume-stub=ext"],
            b"pub fn ext(x: &&u8) -> u8 { **x }\npub fn f(a: &u8) -> u8 { ext(&a) }\n",
            "which Profile v2 does not admit in this signature",
        ),
        (
            "stub-holder-parameter",
            &["--scope=crate", "--assume-stub=ext"],
            b"pub struct W<'a>(pub &'a u8);\n\
              pub fn ext(x: &W<'_>) -> u8 { *x.0 }\npub fn f(a: &u8) -> u8 { ext(&W(a)) }\n",
            "which Profile v2 does not admit in this signature",
        ),
        // Only references and data without a heap handle may be behind the
        // outer reference.
        (
            "raw-pointer-field",
            &["--scope=crate"],
            b"pub struct W<'a>(pub &'a u8, pub *const u8);\npub fn f(w: &W<'_>) -> u8 { *w.0 }\n",
            "outside the Profile v2 type fragment",
        ),
        (
            "vec-field",
            &["--scope=crate"],
            b"pub struct W<'a>(pub &'a u8, pub Vec<u8>);\npub fn f(w: &W<'_>) -> u8 { *w.0 }\n",
            "outside the Profile v2 type fragment",
        ),
        (
            "slice-of-holders",
            &["--scope=crate"],
            b"pub struct W<'a>(pub &'a u8);\npub fn f(w: &[W<'_>]) -> usize { w.len() }\n",
            "outside the Profile v2 type fragment",
        ),
        (
            "array-of-references",
            &["--scope=crate"],
            b"pub fn f(w: &[&u8; 2]) -> u8 { *w[0] }\n",
            "outside the Profile v2 type fragment",
        ),
        // A call can store a reference in its caller's memory through these
        // parameters too, but `Trusted.MirSemantics.tyStoresRefsV2` knows only
        // the places that are admitted.
        (
            "slot-in-tuple",
            &["--scope=crate"],
            b"pub fn f<'a>(slot: &mut (&'a u8, u8), x: &'a u8) { slot.0 = x; }\n",
            "outside the Profile v2 type fragment",
        ),
        (
            "slot-in-slice",
            &["--scope=crate"],
            b"pub fn f<'a>(slots: &mut [&'a u8], x: &'a u8) { slots[0] = x; }\n",
            "outside the Profile v2 type fragment",
        ),
        (
            "slot-in-array",
            &["--scope=crate"],
            b"pub fn f<'a>(slots: &mut [&'a u8; 2], x: &'a u8) { slots[0] = x; }\n",
            "outside the Profile v2 type fragment",
        ),
        (
            "slot-in-vec",
            &["--scope=crate"],
            b"pub fn f<'a>(slots: &mut Vec<&'a u8>, x: &'a u8) { slots.push(x); }\n",
            "outside the Profile v2 type fragment",
        ),
        (
            "slot-in-box",
            &["--scope=crate"],
            b"pub fn f<'a>(slot: &mut Box<&'a u8>, x: &'a u8) { **slot = x; }\n",
            "outside the Profile v2 type fragment",
        ),
        (
            "slot-behind-raw-pointer",
            &["--scope=crate"],
            b"pub unsafe fn f<'a>(slot: *mut &'a u8, x: &'a u8) { unsafe { *slot = x } }\n",
            "outside the Profile v2 type fragment",
        ),
        (
            "slot-in-cell",
            &["--scope=crate"],
            b"pub fn f<'a>(slot: &core::cell::Cell<&'a u8>, x: &'a u8) { slot.set(x); }\n",
            "unsupported type",
        ),
        // The checks of the arguments do not look into a cell, and this mode
        // has none (`Trusted.MirSemantics.bodyTakesPtrInCellV2`).
        (
            "reference-in-cell",
            &["--scope=crate"],
            b"pub fn f(c: core::cell::Cell<&&mut u8>) { let _ = c; }\n",
            "unsupported type: std::cell::Cell<&",
        ),
        (
            "reference-in-unsafe-cell",
            &["--scope=crate"],
            b"pub fn f(c: core::cell::UnsafeCell<&Vec<u8>>) { let _ = c; }\n",
            "unsupported type: std::cell::UnsafeCell<&",
        ),
        (
            "reference-in-cell-field",
            &["--scope=crate"],
            b"pub struct S<'a> { c: core::cell::Cell<&'a u8> }\npub fn f(s: S<'_>) { let _ = s; }\n",
            "interior-mutable or unsafe-field structs are unsupported",
        ),
        (
            "reference-in-local-cell",
            &["--scope=crate"],
            b"pub fn f(x: &u8) { let c = core::cell::UnsafeCell::new(x); let _ = c; }\n",
            "unsupported type: std::cell::UnsafeCell<&",
        ),
        // The payload of an `Option` may be a reference to a reference to plain
        // data, but not to a place that holds references itself.
        (
            "option-of-nested-reference",
            &["--scope=crate"],
            b"pub fn f(w: Option<&&&u8>) -> bool { if let Some(_) = w { true } else { false } }\n",
            "outside the Profile v2 type fragment",
        ),
        // `mem::replace` and `mem::swap` have no contract for such a place.
        (
            "replaced-reference",
            &["--scope=crate"],
            b"pub fn f<'a>(r: &mut &'a u8, x: &'a u8) -> &'a u8 { core::mem::replace(r, x) }\n",
            "`mem::replace` and `mem::swap` take plain or owned data",
        ),
        (
            "swapped-holders",
            &["--scope=crate"],
            b"pub struct W<'a>(pub &'a u8);\n\
              pub fn f<'a>(a: &mut W<'a>, b: &mut W<'a>) { core::mem::swap(a, b) }\n",
            "`mem::replace` and `mem::swap` take plain or owned data",
        ),
    ] {
        let fixture = Capture::new(source);
        let out = fixture.command().args(args).output().unwrap();
        assert_refused(name, &fixture, &out, expected);
    }
}

/// Only the sequential model follows stored references as above. Tree Borrows
/// has rules of its own for them, and the concurrent model has none. So these
/// functions are captured or refused in the other two modes whatever the
/// sequential model admits.
#[test]
fn the_other_modes_have_their_own_rules_for_stored_references() {
    const ONE: &str = "pub struct One<'a>(pub &'a u8);";
    const NESTED: &str = "pub struct Nested<'a>(pub &'a &'a u8);";
    const CURSOR: &str = "pub struct Cursor<'a> { pub word: Option<&'a u64>, pub at: u8 }";
    const HOLDER: &str = "#[derive(Clone, Copy)] pub struct Pair { pub a: u64, pub b: u64 }\n\
                          pub struct Holder<'a> { pub pair: &'a mut Pair }";
    let copy = "copied out of a `& &mut T` may only be reborrowed shared or read";
    let local = "outside the Profile v2 type fragment";
    let field = "outside the Profile v2 owned data fragment";
    let size = "unsupported core::mem::size_of type";
    for (types, function, tree_borrows, concurrent) in [
        // An `Option<&T>` in memory.
        (
            "",
            "f(x: Option<&u8>) -> u8 { match x { Some(ref v) => **v, None => 0 } }",
            None,
            Some("in-memory downcast of Option"),
        ),
        ("", "f(x: Option<&u8>) -> bool { x.is_some() }", None, Some(local)),
        ("", "f() -> usize { core::mem::size_of::<Option<&'static u8>>() }", None, Some(size)),
        (CURSOR, "f(c: Cursor<'_>) -> u8 { c.at }", None, Some("lacks layout")),
        // References to places that hold references.
        (ONE, "f(w: &One<'_>) -> u8 { *w.0 }", None, Some(local)),
        ("", "f(p: &mut &u8) -> u8 { **p }", None, Some(local)),
        ("", "f(a: &&u8) -> u8 { **a }", None, Some("does not admit in this signature")),
        ("", "f(a: &&[u8]) -> usize { a.len() }", None, None),
        ("", "f(a: &u8) -> u8 { let r = &a; **r }", None, None),
        // Tree Borrows has a third level only for bytes.
        ("", "f(a: &u8) -> u8 { let r = &a; let q = &r; ***q }", None, Some(local)),
        (
            "",
            "f(a: &u32) -> u32 { let r = &a; let q = &r; ***q }",
            Some("outside the Profile v3 Tree Borrows type fragment"),
            Some(local),
        ),
        (NESTED, "f(n: Nested<'_>) -> u8 { **n.0 }", Some(field), Some(field)),
        (
            ONE,
            "f() -> usize { core::mem::size_of::<&'static One<'static>>() }",
            Some(size),
            Some(size),
        ),
        // A match guard leaves behind an unused local of type `&&u8`.
        (ONE, "f(w: One<'_>) -> u8 { match w { One(r) if *r > 3 => 1, _ => 0 } }", None, None),
        // Copies out from behind a shared reference.
        (HOLDER, "f(h: &Holder<'_>) -> u64 { let p: Pair = *h.pair; p.a }", None, Some(local)),
        ("", "f(w: &&mut &mut u8) -> u8 { ***w }", Some(copy), Some(copy)),
    ] {
        let source = format!("{types}\npub fn {function}\n");
        for (mode, expected) in
            [("--experimental-tree-borrows", tree_borrows), ("--concurrent", concurrent)]
        {
            let fixture = Capture::new(source.as_bytes());
            let out = fixture.command().args(["--scope=crate", mode]).output().unwrap();
            let name = format!("{mode} {function}");
            match expected {
                None => assert!(out.status.success(), "{name}: {}\n{}", stdout(&out), stderr(&out)),
                Some(reason) => assert_refused(&name, &fixture, &out, reason),
            }
        }
    }
}

/// A match guard also leaves behind an unused local of type `&Option<&u8>`.
/// Nothing in the body depends on the type of such a local, so it is `()` in
/// the default profile, too, as in the modes that do not admit it.
#[test]
fn an_unused_local_is_no_reference_to_a_stored_reference() {
    let source = b"
        pub fn one(o: Option<&u8>, b: bool) -> u8 { match o { Some(_) if b => 1, _ => 0 } }
        pub fn two(w: &u8, o: Option<&u8>, b: bool) -> u8 {
            match (w, o) { (_, Some(_)) if b => 1, (x, _) => *x }
        }
    ";
    for mode in [None, Some("--experimental-tree-borrows"), Some("--concurrent")] {
        let fixture = Capture::new(source);
        let out = fixture.command().arg("--scope=crate").args(mode).output().unwrap();
        assert!(out.status.success(), "{mode:?}: {}\n{}", stdout(&out), stderr(&out));
        let manifest = fixture.manifest();
        for body in manifest["program"]["bodies"].as_array().unwrap() {
            let locals = body["local_tys"].as_array().unwrap();
            let units = locals.iter().filter(|ty| ty["kind"] == "unit").count();
            assert_eq!(units, 1, "{mode:?} {}: {locals:?}", body["identity"]);
        }
    }
}

/// No body has a raw pointer next to a reference. A `match` with a guard has a
/// reference to the enum, which is left as an unused local. Where capture makes
/// that local a `()`, the enum holds a reference itself, and no raw pointer may
/// lead to it. So the guard still cannot write to the enum through one.
#[test]
fn refuses_a_raw_pointer_in_a_guard() {
    let mixes = "body mixes reference and raw-pointer locals";
    let mut source = String::from(
        "use std::{array, iter::{Enumerate, Rev}, ops::Range, slice};\n\
         pub enum Int { A(u32), B(u32) }\n\
         pub enum Ref<'a> { A(&'a u32), B(&'a u32) }\n\
         pub enum Unique<'a> { A(&'a mut u32), B(u32) }\n",
    );
    let mut expected = Vec::new();
    for (name, ty, tested, new, to_enum) in [
        ("int", "Int", "Int::A(5)", "Int::B(9)", mixes),
        ("ref", "Ref<'static>", "Ref::A(&5)", "Ref::B(&9)", "of type RawPtr"),
        ("option", "Option<&'static u32>", "Some(&5)", "None", "of type RawPtr"),
        ("result", "Result<&'static u32, u8>", "Ok(&5)", "Err(9)", "of type RawPtr"),
        (
            "unique",
            "Unique<'static>",
            "Unique::A(Box::leak(Box::new(5)))",
            "Unique::B(9)",
            "of type RawPtr",
        ),
        (
            "slice",
            "Option<slice::Iter<'static, u32>>",
            "Some([5].iter())",
            "None",
            "of type RawPtr",
        ),
        ("array", "Option<array::IntoIter<u32, 1>>", "Some([5].into_iter())", "None", mixes),
        ("rev", "Option<Rev<Range<u32>>>", "Some((1..5).rev())", "None", mixes),
        (
            "count",
            "Option<Enumerate<Rev<Range<u32>>>>",
            "Some((1..5).rev().enumerate())",
            "None",
            mixes,
        ),
    ] {
        let variant = tested.split('(').next().unwrap();
        for (kind, parameter, make, place, value, reason) in [
            (
                "local",
                "",
                format!("let mut e: {ty} = {tested}; let p = &raw mut e;"),
                "e",
                new,
                to_enum,
            ),
            ("behind", &*format!("p: *mut {ty}"), String::new(), "*p", new, to_enum),
            ("other", "", format!("let e: {ty} = {tested}; let p = &raw mut n;"), "e", "7", mixes),
        ] {
            source += &format!(
                "pub unsafe fn {name}_{kind}({parameter}) -> u8 {{\n\
                     let mut n = 0u8;\n\
                     {make}\n\
                     match {place} {{\n\
                         {variant}(_) if {{ *p = {value}; false }} => n,\n\
                         {variant}(_) => 2,\n\
                         _ => 3,\n\
                     }}\n\
                 }}\n"
            );
            expected.push((format!("{name}_{kind}"), reason));
        }
    }
    let fixture = Capture::new(source.as_bytes());
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    let result = status(&out);
    let refused = result["unsupported"].as_array().unwrap();
    for (function, reason) in expected {
        let item = refused.iter().find(|item| item["path"] == *function);
        let item = item.unwrap_or_else(|| panic!("{function} is captured: {result}"));
        assert!(item["reason"].as_str().unwrap().contains(reason), "{function}: {item}");
    }
}

/// A function that stores a reference in its caller's memory must leave the
/// caller no pointer to a buffer that it freed
/// (`Trusted.MirSemantics.leavesUsablePtrsV2`). The model follows a buffer that
/// is freed through its owner. `unsafe` code can also free one through a raw
/// pointer, or through a copy of the owner that the caller keeps, and that
/// check relies on capture to refuse each way to do so: because `f` has
/// references next to a raw pointer, because no raw pointer may lead to an
/// owner, or because the function that takes the owner is not supported.
#[test]
fn refuses_buffers_that_are_freed_by_hand() {
    let mixes_pointers = "body mixes reference and raw-pointer locals";
    let outside = "outside the Profile v2 type fragment";
    for (parameter, free, expected) in [
        ("p: *mut u8", "drop(Box::from_raw(p))", mixes_pointers),
        ("p: *mut u8", "drop(core::mem::transmute::<_, Box<u8>>(p))", mixes_pointers),
        ("p: *mut u8", "drop(Vec::from_raw_parts(p, 1, 1))", mixes_pointers),
        ("p: *mut u8", "free(p)", mixes_pointers),
        ("b: &mut Box<u8>", "core::ptr::drop_in_place(b)", outside),
        ("b: &Box<u8>", "drop(core::ptr::read(b))", outside),
        ("v: &Vec<u8>", "drop(core::ptr::read(v))", outside),
        ("b: *mut Box<u8>", "*b = Box::new(1)", outside),
        ("b: &Box<u8>", "drop(core::mem::transmute_copy::<_, Box<u8>>(b))", "transmute_copy"),
        ("b: &mut ManuallyDrop<Box<u8>>", "ManuallyDrop::drop(b)", "ManuallyDrop::<T>::drop"),
        ("b: &mut ManuallyDrop<Box<u8>>", "drop(ManuallyDrop::take(b))", "ManuallyDrop::<T>::take"),
    ] {
        let source = format!(
            "extern crate alloc;\n\
             #[allow(unused_imports)]\n\
             use {{alloc::alloc::dealloc, core::alloc::Layout, core::mem::ManuallyDrop}};\n\
             pub unsafe fn free(p: *mut u8) {{ unsafe {{ dealloc(p, Layout::new::<u8>()) }} }}\n\
             pub unsafe fn f<'a>(slot: &mut &'a u8, x: &'a u8, {parameter}) {{\n\
                 *slot = x;\n\
                 unsafe {{ {free} }}\n\
             }}\n"
        );
        let fixture = Capture::new(source.as_bytes());
        let out = fixture.command().arg("--scope=crate").output().unwrap();
        assert_refused(free, &fixture, &out, expected);
    }
}

/// A stored reference has the size of the target's pointers, and `None` takes
/// the null niche at any width.
#[test]
fn stored_references_have_the_layout_of_the_target() {
    let source = "#![no_std]\n\
        pub struct Cursor<'a> {\n\
            pub words: Option<&'a [u64]>, pub one: Option<&'a u8>, pub at: usize,\n\
        }\n\
        impl<'a> Cursor<'a> {\n\
            pub fn new(words: &'a [u64]) -> Self { Cursor { words: Some(words), one: None, at: 0 } }\n\
            pub fn set(&mut self, one: &'a u8) { self.one = Some(one); self.at += 1; }\n\
            pub fn is_done(&self) -> bool { self.words.is_none() }\n\
        }\n";
    for (target, layout) in [
        ("x86_64-unknown-linux-gnu", "32 3 [0, 16, 24]"),
        ("s390x-unknown-linux-gnu", "32 3 [0, 16, 24]"),
        ("armv7-unknown-linux-gnueabihf", "16 2 [0, 8, 12]"),
        ("i686-unknown-linux-gnu", "16 2 [0, 8, 12]"),
        ("msp430-none-elf", "8 1 [0, 4, 6]"),
    ] {
        let capture = captured_with_core(target, source, &[]);
        let lean = capture.lean_source();
        assert!(lean.contains(&format!(" {layout})")), "{target} {layout}: {lean}");
        compile_captured_lean_if_trusted_sources_present(&capture.output.join("Captured.lean"));
    }
}

/// Behind a shared reference, a stored `&mut T` gives read access only.
/// `rustc` copies it out of its place to reach the pointee, and a use of that
/// copy that could write is refused.
#[test]
fn keeps_mutable_references_behind_shared_references_read_only() {
    let fixture = Capture::new(
        br#"
        pub struct Pair { pub a: u64, pub b: u64 }
        pub struct Holder<'a> { pub pair: &'a mut Pair, pub next: Option<&'a mut u64> }
        pub fn read(h: &Holder<'_>) -> u64 { h.pair.a }
        pub fn reborrow<'b>(h: &'b Holder<'_>) -> &'b Pair { &*h.pair }
        pub fn option(h: &Holder<'_>) -> u64 { match &h.next { Some(n) => **n, None => 0 } }
        "#,
    );
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));

    for (name, body) in [
        ("whole-struct-read", "fn f(h: &Holder<'_>) -> u64 { let p: Pair = *h.pair; p.a }"),
        ("place-mention", "fn f(h: &Holder<'_>) { let _ = *h.pair; }"),
        (
            "associated-type-read",
            "fn f(h: &Generic<Unique<'_>>) -> u64 { let p: Pair = *h.pair; p.a }",
        ),
    ] {
        let source = format!(
            "#[derive(Clone, Copy)]\npub struct Pair {{ pub a: u64, pub b: u64 }}\n\
             pub struct Holder<'a> {{ pub pair: &'a mut Pair }}\n\
             pub trait Slot {{ type Ref; }}\n\
             pub struct Generic<S: Slot> {{ pub pair: S::Ref }}\n\
             pub struct Unique<'a>(core::marker::PhantomData<&'a ()>);\n\
             impl<'a> Slot for Unique<'a> {{ type Ref = &'a mut Pair; }}\npub {body}\n"
        );
        let fixture = Capture::new(source.as_bytes());
        let out = fixture.command().arg("--scope=crate").output().unwrap();
        assert_refused(name, &fixture, &out, "copied out of a `& &mut T` may only be reborrowed");
    }
}
