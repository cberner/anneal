// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use crate::{common::*, targets::captured_with_core};

#[test]
fn captures_usize_range_iterators() {
    let fixture = Capture::new(
        br#"
        pub fn a(n: usize) -> usize { let mut s = 0; for i in 0..n { s ^= i; } s }
        pub fn b(n: usize) -> usize { let mut s = 0; for i in 0..=n { s ^= i; } s }
        pub fn c(n: usize) -> usize { let mut s = 0; for i in (0..n).rev() { s ^= i; } s }
        pub fn d(n: usize) -> usize { let mut s = 0; for i in (0..=n).rev() { s ^= i; } s }
        pub fn post_next(n: usize) -> usize {
            let mut r = 0..n;
            let _ = r.next();
            r.start ^ r.end
        }
        pub fn size() -> usize { core::mem::size_of::<core::ops::Range<usize>>() }
    "#,
    );
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "{out:?}");
    let lean = fixture.lean_source();
    for (op, count) in
        [("rangeNext", 5), ("rangeIntoIter", 4), ("rangeRev", 2), ("rangeInclusiveNew", 2)]
    {
        assert_eq!(lean.matches(&format!("CoreCallOp.{op}")).count(), count, "{op}: {lean}");
    }
}

/// `Range<T>` for `T != usize` and `RangeInclusive<T>` are structs at the
/// offsets of `rustc`'s layout, which for the inclusive range of a one-byte
/// index does not follow the declaration.
#[test]
fn captures_integer_range_iterators() {
    let ints =
        ["u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize"];
    let src: String = ints
        .iter()
        .map(|t| {
            format!(
                "pub fn a_{t}(m: {t}, n: {t}) -> {t} {{ let mut s = 0; for i in m..n {{ s ^= i; }} s }}
                 pub fn b_{t}(m: {t}, n: {t}) -> {t} {{ let mut s = 0; for i in m..=n {{ s ^= i; }} s }}
                 pub fn c_{t}(m: {t}, n: {t}) -> {t} {{ let mut s = 0; for i in (m..n).rev() {{ s = i; }} s }}
                 pub fn d_{t}(m: {t}, n: {t}) -> {t} {{ let mut s = 0; for i in (m..=n).rev() {{ s = i; }} s }}\n"
            )
        })
        .collect();
    let fixture = Capture::new(src.as_bytes());
    let out = fixture.command().args(["--scope=crate", "--shard-min-bodies=100"]).output().unwrap();
    assert!(out.status.success(), "{out:?}");
    let lean = fixture.lean_source();
    for (op, per_type) in
        [("rangeNext", 4), ("rangeIntoIter", 4), ("rangeRev", 2), ("rangeInclusiveNew", 2)]
    {
        let count = lean.matches(&format!("CoreCallOp.{op}")).count();
        assert_eq!(count, per_type * ints.len(), "{op}");
    }
}

/// The bounds have the size and the alignment that the target gives the index
/// type, and the flag of an inclusive range of `isize` follows them.
#[test]
fn integer_ranges_have_the_layout_of_the_target() {
    let source = "#![no_std]\n\
        pub fn a(n: i64) -> i64 { let mut s = 0; for i in -1..n { s ^= i; } s }\n\
        pub fn b(n: isize) -> isize { let mut s = 0; for i in (-1..=n).rev() { s ^= i; } s }\n";
    for (target, wide, word) in [
        ("x86_64-unknown-linux-gnu", "16 3 [0, 8]", "24 3 [0, 8, 16]"),
        ("s390x-unknown-linux-gnu", "16 3 [0, 8]", "24 3 [0, 8, 16]"),
        ("armv7-unknown-linux-gnueabihf", "16 3 [0, 8]", "12 2 [0, 4, 8]"),
        ("i686-unknown-linux-gnu", "16 2 [0, 8]", "12 2 [0, 4, 8]"),
        ("msp430-none-elf", "16 1 [0, 8]", "6 1 [0, 2, 4]"),
    ] {
        let capture = captured_with_core(target, source, &[]);
        let lean = capture.lean_source();
        for layout in [wide, word] {
            assert!(lean.contains(&format!(" {layout})")), "{target} {layout}: {lean}");
        }
        assert_eq!(lean.matches("CoreCallOp.rangeNext").count(), 2, "{target}: {lean}");
        compile_captured_lean_if_trusted_sources_present(&capture.output.join("Captured.lean"));
    }
}

/// `char` implements `Step` but skips the surrogates, and a `RangeFrom` never
/// ends. No contract claims them.
#[test]
fn refuses_other_range_iterator_protocols() {
    let fixture = Capture::new(
        br#"
        pub fn a() { for _ in 'a'..'z' {} }
        pub fn b() { for _ in 'a'..='z' {} }
        pub fn c() { for _ in ('a'..'z').rev() {} }
        pub fn d() { for _ in 0u32.. {} }
        "#,
    );
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    let result = status(&out);
    assert_eq!(result["status"], "unsupported", "{out:?}");
    let errors = result["unsupported"].as_array().unwrap();
    for (name, needle) in [
        ("a", "Iterator for core::ops::range::Range<A>>::next"),
        ("b", "RangeInclusive"),
        ("c", "DoubleEndedIterator for core::ops::range::Range<A>>::next_back"),
        ("d", "Iterator for core::ops::range::RangeFrom<A>>::next"),
    ] {
        assert!(
            errors.iter().any(|item| {
                item["path"] == name && item["reason"].as_str().unwrap().contains(needle)
            }),
            "{name}: {result}"
        );
    }
    fixture.assert_no_capture_artifacts();
}

/// A struct with the fields of a range is not one, so its loop calls the
/// `next` of the crate.
#[test]
fn a_range_lookalike_runs_its_own_next() {
    let fixture = Capture::new(
        br#"
        pub struct Pair { pub start: u32, pub end: u32 }
        impl Iterator for Pair {
            type Item = u32;
            fn next(&mut self) -> Option<u32> { None }
        }
        pub fn e(p: Pair) { for _ in p {} }
        "#,
    );
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "{out:?}");
    let lean = fixture.lean_source();
    assert_eq!(lean.matches("CoreCallOp.range").count(), 0, "{lean}");
}

#[test]
fn captures_slice_iterators() {
    let fixture = Capture::new(
        br#"
        pub fn a(d: &[u64]) -> u64 { let mut s = 0; for x in d { s ^= *x; } s }
        pub fn b(d: &[u64]) -> u64 {
            let mut s = 0;
            for (i, x) in d.iter().enumerate() { s ^= *x ^ (i as u64); }
            s
        }
        pub fn c(d: &mut [u64]) { for x in d.iter_mut() { *x ^= 1; } }
        pub fn e(d: &mut [u64]) {
            for (i, x) in d.iter_mut().enumerate() { *x ^= i as u64; }
        }
        pub fn f(a: &mut [u64], b: &[u64]) {
            for (x, y) in a.iter_mut().zip(b) { *x ^= *y; }
        }
        pub fn g(d: &[u8]) -> usize {
            let mut n = 0;
            for c in d.chunks_exact(8) { n ^= c.len(); }
            n
        }
        pub fn h(d: &[u8]) -> usize {
            let mut n = 0usize;
            for (i, c) in d.chunks_exact(4).enumerate() { n = n.wrapping_add(i ^ c[0] as usize); }
            n
        }
        pub fn j(d: &[[u8; 64]]) -> usize {
            let mut n = 0;
            for (g, group) in d.chunks_exact(4).enumerate() {
                for (j, stripe) in group.iter().enumerate() { n ^= (g * 4 + j) ^ stripe.len(); }
            }
            n
        }
    "#,
    );
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "{out:?}");
    let lean = fixture.lean_source();
    for (op, count) in [
        ("sliceNext", 9),
        ("sliceIter", 6),
        ("sliceIntoIter", 8),
        ("sliceEnumerate", 5),
        ("sliceZip", 1),
        ("sliceChunksExact", 3),
    ] {
        assert_eq!(lean.matches(&format!("CoreCallOp.{op}")).count(), count, "{op}: {lean}");
    }
}

/// Tree Borrows has rules for ranges, but not for slice iterators.
#[test]
fn tree_borrows_captures_range_loops_only() {
    let args = ["--scope=crate", "--panic=abort", "--experimental-tree-borrows"];
    let fixture = Capture::new(
        br#"
        pub fn a(n: usize) -> usize { let mut s = 0; for i in 0..n { s ^= i; } s }
        pub fn b(n: usize) -> usize { let mut s = 0; for i in 0..=n { s ^= i; } s }
        pub fn c(n: usize) -> usize { let mut s = 0; for i in (0..=n).rev() { s ^= i; } s }
    "#,
    );
    let out = fixture.command().args(args).output().unwrap();
    assert!(out.status.success(), "{out:?}");
    let lean = fixture.lean_source();
    for (op, count) in
        [("rangeNext", 3), ("rangeIntoIter", 3), ("rangeRev", 1), ("rangeInclusiveNew", 2)]
    {
        assert_eq!(lean.matches(&format!("CoreCallOp.{op}")).count(), count, "{op}: {lean}");
    }

    let fixture = Capture::new(
        br#"
        pub fn iter(d: &[u64]) -> usize { let mut n = 0; for _ in d.iter() { n ^= 1; } n }
        pub fn iter_mut(d: &mut [u64]) { for x in d.iter_mut() { *x ^= 1; } }
        pub fn chunks_exact(d: &[u8]) -> usize {
            let mut n = 0;
            for c in d.chunks_exact(8) { n ^= c.len(); }
            n
        }
    "#,
    );
    let out = fixture.command().args(args).arg("--report-unsupported").output().unwrap();
    let result = status(&out);
    assert_eq!(result["status"], "unsupported", "{out:?}");
    for name in ["iter", "iter_mut", "chunks_exact"] {
        let call = format!("unsupported core/alloc call `core::slice::<impl [T]>::{name}`");
        let refused = result["report"]["by_item"][name].as_array().unwrap();
        assert!(refused.iter().any(|item| item["reason"] == call), "{name}: {result}");
    }
}

#[test]
fn refuses_observable_slice_iterator_layout() {
    let fixture = Capture::new(
        br#"
        pub struct Holder<'a>(pub std::slice::Iter<'a, u8>);
        pub fn within(h: Holder<'_>) -> [usize; 2] { unsafe { std::mem::transmute(h) } }
        pub fn transmute(s: &[u8]) -> [usize; 2] { unsafe { std::mem::transmute(s.iter()) } }
        pub fn count(s: &[u8]) -> usize { s.chunks_exact(4).enumerate().count() }
        pub fn bytes(s: &[u8]) -> [usize; 6] {
            unsafe { std::mem::transmute(s.chunks_exact(4).enumerate()) }
        }
        pub fn twice(s: &[u8]) { for _ in s.chunks_exact(4).enumerate().enumerate() {} }
        pub fn zipped(s: &[u8]) { for _ in s.chunks_exact(4).enumerate().zip(s) {} }
        pub fn exclusive(s: &mut [u8]) {
            for (i, c) in s.chunks_exact_mut(4).enumerate() { c[0] = i as u8; }
        }
        pub fn uneven(s: &[u8]) { for _ in s.chunks(4).enumerate() {} }
        "#,
    );
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    let result = status(&out);
    assert_eq!(result["status"], "unsupported", "{out:?}");
    let errors = result["unsupported"].as_array().unwrap();
    for (name, needle) in [
        ("within", "which holds the private state of an iterator"),
        ("transmute", "which holds the private state of an iterator"),
        ("bytes", "which holds the private state of an iterator"),
        // No other chunk iterator or adapter shares the state of an enumerated
        // `ChunksExact`.
        ("twice", "enumerate::Enumerate"),
        ("zipped", "std::iter::Zip"),
        ("exclusive", "ChunksExactMut"),
        ("uneven", "std::slice::Chunks"),
    ] {
        assert!(errors.iter().any(|item| {
            item["path"] == name && item["reason"].as_str().unwrap().contains(needle)
        }), "{result}");
    }
    fixture.assert_no_capture_artifacts();
}

#[test]
fn rejects_nested_references_inside_iterator_shaped_option() {
    let fixture = Capture::new(
        br#"
        pub fn nested(x: &u8) -> usize {
            let v: Option<(usize, &&u8)> = Some((1, &x));
            match v { Some((i, p)) => i ^ (**p as usize), None => 0 }
        }
        "#,
    );
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    let result = status(&out);
    assert_eq!(result["status"], "unsupported", "{out:?}");
    assert!(result["unsupported"][0]["reason"].as_str().unwrap().contains("Option"), "{result}");
    fixture.assert_no_capture_artifacts();
}
