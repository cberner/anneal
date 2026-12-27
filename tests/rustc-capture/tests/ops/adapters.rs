// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Iterators over elements of any type, iterators over an array or a `Vec` by
//! value, and the iterator adapters of `core`, whose methods run as the
//! library's own MIR.

use crate::common::*;

/// How often `lean` makes the iterator operation `op`.
fn count(lean: &str, op: &str) -> usize {
    lean.matches(&format!("(Trusted.MirAst.CoreCallOp.iterator .{op})")).count()
}

/// Capture `source` in the sequential model, check that the Lean compiles, and
/// return it.
fn captured(name: &str, source: &str) -> String {
    let fixture = Capture::new(source.as_bytes());
    let out = fixture.command().args(["--scope=crate", "--panic=abort"]).output().unwrap();
    assert!(out.status.success(), "{name}: {}\n{}", stdout(&out), stderr(&out));
    compile_captured_lean_if_trusted_sources_present(&fixture.output.join("Captured.lean"));
    fixture.lean_source()
}

#[test]
fn slice_iterators_yield_elements_of_any_type() {
    let lean = captured(
        "elements",
        r#"
        pub struct P { pub w: usize }
        pub fn tuple(v: &[(u32, u32)]) -> u32 { let mut s = 0; for (a, _) in v.iter() { s ^= *a; } s }
        pub fn structs(v: &mut [P]) { for x in v { x.w ^= 1; } }
        pub fn vecs(v: &Vec<Vec<u8>>) -> usize { let mut s = 0; for x in v { s ^= x.len(); } s }
        pub fn vecs_mut(v: &mut Vec<Vec<u8>>) { for x in v { x.push(1); } }
        pub fn pairs(v: &[P], w: &[Option<u32>]) -> usize {
            let mut n = 0;
            for (i, _) in v.iter().enumerate() { n ^= i; }
            for (p, o) in v.iter().zip(w) { n ^= p.w ^ o.is_some() as usize; }
            n
        }
        "#,
    );
    assert_eq!(lean.matches("CoreCallOp.sliceNext").count(), 6, "{lean}");
}

#[test]
fn an_array_is_iterated_by_value() {
    let lean = captured(
        "arrays",
        r#"
        pub struct P { pub w: usize }
        pub fn ints(a: usize, b: usize) -> usize { let mut s = 0; for x in [a, b] { s ^= x; } s }
        pub fn structs(v: [P; 3]) -> usize { v.into_iter().map(|p| p.w).fold(0, |a, b| a ^ b) }
        pub fn first(v: [u128; 2]) -> Option<u128> { for x in v { if x > 3 { return Some(x); } } None }
        pub fn none(v: [(); 0]) -> usize { v.into_iter().len() }
        pub fn collect(v: [(u8, u32); 2]) -> Vec<u32> { v.into_iter().map(|x| x.1).collect() }
        pub fn extend(v: &mut Vec<u8>) { v.extend([1, 2]); }
        // The iterators have drop glue that does nothing, here in an `Option`.
        pub fn flat(v: &[u8]) -> u8 {
            let mut s = 0;
            for x in v.iter().flat_map(|x| [*x, 1]) { s ^= x; }
            s
        }
        pub fn chain(a: [u8; 2], b: [u8; 3]) -> u8 {
            let mut s = 0;
            for x in a.into_iter().chain(b) { s ^= x; }
            s
        }
        "#,
    );
    for (op, n) in [("arrayIntoIter", 9), ("arrayNext", 9), ("sizeHint", 3)] {
        assert_eq!(count(&lean, op), n, "{op}: {lean}");
    }
}

#[test]
fn a_vec_is_iterated_by_value_and_drained() {
    let lean = captured(
        "owned",
        r#"
        pub fn owned(v: Vec<Vec<u8>>) -> usize { let mut s = 0; for x in v { s ^= x.len(); } s }
        pub fn drain(v: &mut Vec<Option<Vec<u16>>>, out: &mut Vec<Vec<u16>>, n: usize) {
            for x in v.drain(0..n) { out.push(x.unwrap()); }
        }
        "#,
    );
    // The panic of `unwrap` ends the run without dropping the `Drain`.
    let ops = [("vecIntoIter", 1), ("vecNext", 1), ("vecDrain", 1), ("drainNext", 1)];
    for (op, n) in ops.into_iter().chain([("drainDrop", 1)]) {
        assert_eq!(count(&lean, op), n, "{op}: {lean}");
    }

    // The library makes a `Range` of every range, and the drop of a value that
    // holds a `Drain` ends the `Drain`.
    let lean = captured(
        "ranges",
        r#"
        pub fn all(v: &mut Vec<u8>) -> Vec<u16> { v.drain(..).map(u16::from).collect() }
        pub fn from(v: &mut Vec<u8>, n: usize) { v.drain(n..); }
        pub fn to(v: &mut Vec<u8>, w: &mut Vec<u8>, n: usize) { w.extend(v.drain(..n)); }
        "#,
    );
    for (op, n) in [("vecDrain", 3), ("drainNext", 2), ("drainDrop", 3), ("sizeHint", 2)] {
        assert_eq!(count(&lean, op), n, "{op}: {lean}");
    }
}

/// The body of an adapter's method calls the methods of the iterator that it
/// wraps, which end in the contracts for slice iterators and ranges.
#[test]
fn adapters_run_the_methods_of_the_library() {
    let next = |n| ("sliceNext", n);
    for (name, source, want) in [
        (
            "rev",
            "pub fn f(v: &[u8]) -> u8 { let mut s = 0; for x in v.iter().rev() { s ^= *x; } s }",
            vec![("sliceNextBack", 1)],
        ),
        (
            "skip",
            "pub fn f(v: &[u8]) -> u8 { let mut s = 0; for x in v.iter().skip(2) { s ^= *x; } s }",
            vec![("sliceNth", 1), next(1)],
        ),
        (
            "take",
            "pub fn f(v: &[u8]) -> u8 { let mut s = 0; for x in v.iter().take(2) { s ^= *x; } s }",
            vec![next(1)],
        ),
        (
            "chain",
            "pub fn f(a: &[u8], b: &[u8]) -> u8 {\n\
                 let mut s = 0;\n\
                 for x in a.iter().chain(b) { s ^= *x; }\n\
                 s\n\
             }",
            vec![next(2)],
        ),
        (
            "filter",
            "pub fn f(v: &[u8]) -> usize { v.iter().filter(|x| **x != 0).count() }",
            vec![next(1)],
        ),
        (
            "map-collect",
            "pub fn f(v: &[u16]) -> Vec<usize> { v.iter().map(|x| *x as usize).collect() }",
            vec![next(1), ("sizeHint", 1)],
        ),
        (
            "filter-map-collect",
            "pub fn f(v: &[Option<u16>]) -> Vec<u16> { v.iter().filter_map(|x| *x).collect() }",
            // The first item decides whether the `Vec` allocates.
            vec![next(2), ("sizeHint", 0)],
        ),
        (
            "extend",
            "pub fn f(v: &mut Vec<u8>, w: &[u8]) { v.extend(w.iter().rev().cloned()); v.extend(w.iter()); }",
            vec![next(1), ("sliceNextBack", 1), ("sizeHint", 2)],
        ),
        (
            "flat-map",
            "pub fn f(v: &[Vec<u8>]) -> u8 {\n\
                 let mut s = 0;\n\
                 for x in v.iter().flat_map(|r| r.iter()) { s ^= *x; }\n\
                 s\n\
             }",
            vec![next(3)],
        ),
        (
            "flatten",
            "pub fn f(v: &[Option<u8>]) -> u8 { let mut s = 0; for x in v.iter().flatten() { s ^= *x; } s }",
            vec![next(1)],
        ),
        (
            "once",
            "pub fn f(v: &[u8], x: &u8) -> u8 {\n\
                 let mut s = 0;\n\
                 for x in v.iter().chain(std::iter::once(x)) { s ^= *x; }\n\
                 s\n\
             }",
            vec![next(1)],
        ),
        (
            "by-ref",
            "pub fn f(v: &[u8]) -> Option<&u8> {\n\
                 let mut i = v.iter();\n\
                 for _ in i.by_ref().take(2) {}\n\
                 i.next()\n\
             }",
            vec![next(2)],
        ),
        ("sum", "pub fn f(v: &[u32]) -> u32 { v.iter().sum() }", vec![next(1)]),
        (
            "len",
            "pub fn f(v: &[u32]) -> usize { v.iter().map(|x| x ^ 1).len() }",
            vec![("sizeHint", 1)],
        ),
        (
            "find",
            "pub fn f(v: &[(u8, u8)]) -> Option<&(u8, u8)> { v.iter().find(|x| x.0 == 1) }",
            vec![next(1)],
        ),
    ] {
        let lean = captured(name, source);
        for (op, n) in want {
            let found = if op == "sliceNext" {
                lean.matches("CoreCallOp.sliceNext").count()
            } else {
                count(&lean, op)
            };
            assert_eq!(found, n, "{name}: {op}: {lean}");
        }
    }
}

/// An adapter over an iterator of the crate calls the crate's `next`. One over
/// a range needs no slice.
#[test]
fn adapters_wrap_ranges_and_iterators_of_the_crate() {
    let source = r#"
        pub struct Down(pub u32);
        impl Iterator for Down {
            type Item = u32;
            fn next(&mut self) -> Option<u32> { self.0 = self.0.checked_sub(1)?; Some(self.0) }
        }
        pub fn own(n: u32) -> u32 { Down(n).map(|x| x ^ 1).fold(0, |a, b| a ^ b) }
        pub fn plain(d: Down) -> u32 { let mut s = 0; for x in d { s ^= x; } s }
        pub fn range(n: usize) -> Vec<u8> { (0..n).map(|x| x as u8).collect() }
        pub fn count(n: usize) -> usize { (0..n).filter(|x| *x ^ 5 > 3).count() }
        pub fn hint(n: usize) -> usize { (0..n).map(|x| x ^ 1).len() }
        pub fn position(n: usize) -> Option<usize> { (0..n).position(|x| x ^ 5 == 3) }
    "#;
    let lean = captured("own", source);
    assert_eq!(lean.matches("CoreCallOp.sliceNext").count(), 0, "{lean}");
}

/// An adapter calls the methods that an iterator of the crate overrides, as the
/// library's own bodies do. A loop over `next` would not.
#[test]
fn adapters_call_the_methods_that_the_crate_overrides() {
    let own = |method| {
        format!(
            "pub struct Own(pub u32);\n\
             impl Iterator for Own {{\n\
                 type Item = u32;\n\
                 fn next(&mut self) -> Option<u32> {{ self.0 = self.0.checked_sub(1)?; Some(self.0) }}\n\
                 {method}\n\
             }}\n"
        )
    };
    let count = own("fn count(self) -> usize { 100 }");
    let nth = own("fn nth(&mut self, _: usize) -> Option<u32> { None }");
    for (own, method, body, calls) in [
        (&count, "count", "o.enumerate().count()", 1),
        (&count, "count", "o.chain(Own(2)).count()", 2),
        (&nth, "nth", "o.skip(2).sum::<u32>() as usize", 1),
        (&nth, "nth", "o.skip(2).any(|x| x == 2) as usize", 1),
    ] {
        let source = format!("{own}pub fn selected(o: Own) -> usize {{ {body} }}\n");
        let fixture = Capture::new(source.as_bytes());
        let out = fixture.selected_command().arg("--panic=abort").output().unwrap();
        assert!(out.status.success(), "{body}: {}\n{}", stdout(&out), stderr(&out));
        let manifest = fixture.manifest();
        let bodies = manifest["program"]["bodies"].as_array().unwrap();
        let selected = bodies.iter().find(|b| b["identity"] == "rust-path-v1::selected").unwrap();
        let callee =
            format!("rust-path-v1::<Own as core::iter::traits::iterator::Iterator>::{method}");
        let terminators = selected["blocks"].as_array().unwrap().iter().map(|b| &b["terminator"]);
        let found = terminators
            .filter_map(|t| t["callee"].as_u64())
            .filter(|callee_index| bodies[*callee_index as usize]["identity"] == callee);
        assert_eq!(found.count(), calls, "{body}: {selected}");
    }
}

#[test]
fn extend_from_vec_of_unpadded_records() {
    let lean = captured(
        "extend_records",
        "pub struct S(pub u32, pub u32);
         pub fn selected(v: &mut Vec<S>, w: Vec<S>) { v.extend(w); }",
    );
    assert_eq!(count(&lean, "vecIntoIter"), 1);
}

/// The library's own code runs where a loop over `next` would differ, and is
/// refused if it needs something that the model lacks.
#[test]
fn refuses_iterations_that_no_loop_over_next_replaces() {
    for (name, source, panic, expected) in [
        // `count` panics if a `usize` does not hold the number.
        (
            "count-of-a-range",
            "pub fn selected(n: usize) -> usize { (0..=n).count() }",
            "abort",
            "RangeInclusive<A>>::count",
        ),
        // The library reads the items by index and may leave out the first one.
        (
            "take-of-a-skip",
            "pub fn selected(v: &[u8]) -> Vec<u8> { v.iter().map(|x| x ^ 1).skip(1).take(3).collect() }",
            "abort",
            "does not take one item after another",
        ),
        // The caller can go on with the iterator, which the library leaves in
        // another state than a loop over `next` does.
        (
            "collect-from-a-borrowed-take",
            "pub fn selected(v: &[u8]) -> Vec<u8> { v.iter().copied().take(3).by_ref().collect() }",
            "abort",
            "does not take one item after another",
        ),
        (
            "size-hint-of-the-crate",
            "pub struct Own;\n\
             impl Iterator for Own {\n\
                 type Item = u32;\n\
                 fn next(&mut self) -> Option<u32> { None }\n\
                 fn size_hint(&self) -> (usize, Option<usize>) { (0, None) }\n\
             }\n\
             pub fn selected(o: Own) -> Vec<u32> { o.filter(|x| *x > 0).collect() }",
            "abort",
            "it calls a `size_hint` that the crate defines",
        ),
        // The library sets the length of the `Vec` after the last item, and the
        // loop with each one. An abort in between shows that to the caller.
        (
            "extend-that-may-abort",
            "pub fn selected(v: &mut Vec<u8>, w: &[u8]) { v.extend(w.iter().map(|x| x ^ 1)); }",
            "abort",
            "so it still has the old one if",
        ),
        // The library copies the bytes of these items, also those that no field
        // has. The loop moves each item.
        (
            "extend-with-padding",
            "#[derive(Clone, Copy)] pub struct P(pub u32, pub u8);\n\
             pub fn selected(v: &mut Vec<P>, w: &[P]) { v.extend(w.iter()); }",
            "abort",
            "the library copies the bytes of a P with padding",
        ),
        (
            "extend-moving-padding",
            "pub struct P(pub u32, pub u8);\n\
             pub fn selected(v: &mut Vec<P>, w: Vec<P>) { v.extend(w); }",
            "abort",
            "the library copies the bytes of a P with padding",
        ),
        (
            "extend-with-unused-bytes",
            "pub fn selected(v: &mut Vec<Option<u8>>, w: Vec<Option<u8>>) { v.extend(w); }",
            "abort",
            "the library copies the bytes of a std::option::Option<u8> with padding",
        ),
    ] {
        let fixture = Capture::new(source.as_bytes());
        let out = fixture.selected_command().arg(format!("--panic={panic}")).output().unwrap();
        assert_refused(name, &fixture, &out, expected);
    }
}

/// On which iterators `skip`, `find`, `filter`, and `filter_map` run. The first
/// needs an `nth`, which the library otherwise makes from `advance_by`. The
/// others keep an item in a `ControlFlow`. The model has a struct with a
/// reference in one, but no tuple. All of these borrow the iterator, and an
/// `Enumerate` around a slice iterator has contracts for `next` and `size_hint`
/// alone. So no other method that borrows it runs. An adapter that keeps an
/// iterator in an `Option` borrows it there mutably. No body may do that if the
/// iterator has the mark of the `None` in it, unless that is a null reference.
#[test]
fn skips_and_searches_run_on_some_iterators() {
    let skips = "::advance_by";
    let nth = "::nth`";
    let state = "access to the private state of an iterator";
    let tuple = "contains a reference or raw pointer";
    let zip = "unsupported type: std::iter::Zip<";
    let niche = "a write or mutable borrow through a downcast of AdtEnum";
    let closure = "closure value escapes into a call of";
    let mut source = String::from(
        "pub struct Pair<'a>(pub usize, pub &'a u8);\n\
         pub struct Next(pub u8);\n\
         impl Iterator for Next {\n\
             type Item = u8;\n\
             fn next(&mut self) -> Option<u8> { self.0 = self.0.checked_sub(1)?; Some(self.0) }\n\
         }\n\
         pub struct Nth(pub u8);\n\
         impl Iterator for Nth {\n\
             type Item = u8;\n\
             fn next(&mut self) -> Option<u8> { self.0 = self.0.checked_sub(1)?; Some(self.0) }\n\
             fn nth(&mut self, _: usize) -> Option<u8> { self.next() }\n\
         }\n",
    );
    let mut expected = Vec::new();
    for (index, (parameter, iterator, refused)) in [
        ("v: &[u8]", "v.iter().skip(1)", None),
        ("v: &mut [u8]", "v.iter_mut().skip(1)", None),
        ("v: &[u8]", "v.iter().copied().skip(1)", None),
        ("v: &[u8]", "v.iter().take(3).skip(1)", None),
        ("v: &[u8]", "v.iter().skip(1).skip(1)", None),
        ("v: &[u8]", "v.iter().fuse().skip(1)", None),
        ("v: &[u8]", "v.iter().by_ref().skip(1)", None),
        ("v: &[u8]", "v.iter().copied().enumerate().skip(1)", None),
        ("n: u8", "Nth(n).skip(1)", None),
        ("n: u8", "Nth(n).enumerate().skip(1)", None),
        ("n: u8", "Next(n).skip(1)", Some(skips)),
        ("n: u8", "Nth(n).map(|x| x).skip(1)", Some(skips)),
        ("v: &[u8]", "v.iter().cloned().skip(1)", Some(skips)),
        ("v: &[u8]", "v.iter().chain(v).skip(1)", Some(skips)),
        ("v: Vec<u8>", "v.into_iter().skip(1)", Some(skips)),
        ("v: &[u8]", "v.iter().rev().skip(1)", Some("::nth_back`")),
        ("n: u8", "(0..n).skip(1)", Some(nth)),
        ("v: &[u8]", "v.chunks_exact(2).skip(1)", Some(nth)),
        ("v: &[u8]", "v.iter().enumerate().skip(1)", Some(state)),
        ("v: &[u8]", "v.iter().map(|x| Pair(1, x)).filter(|p| *p.1 > 1)", None),
        ("v: &[u8]", "0..v.iter().map(|x| Pair(1, x)).find(|p| *p.1 > 1).map_or(0, |p| p.0)", None),
        ("v: &[u8]", "v.iter().filter_map(|x| if *x > 1 { Some(Pair(1, x)) } else { None })", None),
        ("v: &[u8]", "v.iter().map(|x| (1, x)).filter(|p| *p.1 > 1)", Some(tuple)),
        (
            "v: &[u8]",
            "v.iter().filter_map(|x| if *x > 1 { Some((1, x)) } else { None })",
            Some(tuple),
        ),
        ("v: &[u8]", "v.iter().copied().enumerate().filter(|p| p.1 > 1)", None),
        ("v: &[u8]", "v.iter().enumerate().filter_map(|(i, _)| Some(i))", Some(state)),
        ("v: &[u8], w: &[u8]", "v.iter().zip(w).filter(|p| *p.0 > 1)", Some(tuple)),
        (
            "v: &[u8], w: &[u8]",
            "v.iter().zip(w).filter_map(|p| if *p.0 > 1 { Some(p) } else { None })",
            Some(tuple),
        ),
        (
            "v: &[u8], w: &[u8]",
            "0..u8::from(v.iter().zip(w).find(|p| *p.0 > 1).is_some())",
            Some(tuple),
        ),
        ("v: &[u8]", "0..v.iter().enumerate().next().map_or(0, |(i, _)| i)", None),
        ("v: &[u8]", "0..v.iter().enumerate().nth(1).map_or(0, |(i, _)| i)", Some(state)),
        ("v: &[u8]", "0..v.iter().enumerate().next_back().map_or(0, |(i, _)| i)", Some(state)),
        ("v: &[u8]", "0..v.iter().enumerate().position(|(i, _)| i > 1).unwrap_or(0)", Some(state)),
        ("v: &[u8]", "0..u8::from(v.iter().enumerate().any(|(i, _)| i > 1))", Some(state)),
        ("v: &[u8]", "v.iter().enumerate().rev()", Some(state)),
        ("v: Vec<u8>", "v.into_iter().map(|x| x ^ 1).filter(|x| *x > 1).take(3).enumerate()", None),
        ("v: Vec<u8>", "v.into_iter().zip(0..3)", Some(zip)),
        ("v: &[u8]", "v.iter().zip(0..3)", Some(zip)),
        ("v: Vec<u8>", "v.into_iter().rev()", Some("::next_back`")),
        ("v: [u8; 2]", "v.into_iter().rev()", Some("::next_back`")),
        ("v: Vec<u8>, w: Vec<u8>", "v.into_iter().chain(w)", Some(niche)),
        ("v: Vec<u8>", "v.into_iter().fuse()", Some(niche)),
        ("v: Vec<Vec<u8>>", "v.into_iter().flatten()", Some(niche)),
        ("v: Vec<Vec<u8>>", "0..v.into_iter().flatten().fold(0, |n, x| n ^ x)", None),
        ("n: u8", "(0..n).chain(0..n)", None),
        ("n: u8", "(0..n).chain(0..n).chain(0..n)", Some(niche)),
        ("v: [u8; 2], w: [u8; 2]", "v.into_iter().chain(w)", None),
        ("v: [u8; 2], w: [u8; 2]", "v.into_iter().chain(w).fuse()", Some(niche)),
        ("v: &mut Vec<u8>, w: [u8; 2]", "w.into_iter().chain(v.drain(..))", None),
        ("v: &mut Vec<u8>, w: [u8; 2]", "v.drain(..).chain(w)", Some("Drop of enum")),
        ("v: &[Vec<u8>]", "v.iter().flat_map(|x| x.iter().copied())", None),
        ("v: &[Vec<u8>]", "v.iter().flat_map(|x| x.iter().map(|y| y ^ 1))", Some(closure)),
    ]
    .into_iter()
    .enumerate()
    {
        let function = format!("f{index}");
        source += &format!(
            "pub fn {function}({parameter}) -> u8 {{\n\
                 let mut n = 0;\n\
                 for _ in {iterator} {{ n ^= 1; }}\n\
                 n\n\
             }}\n"
        );
        expected.push((function, iterator, refused));
    }
    let fixture = Capture::new(source.as_bytes());
    let args = ["--scope=crate", "--panic=abort", "--report-unsupported"];
    let out = fixture.command().args(args).output().unwrap();
    let result = status(&out);
    let found = result["unsupported"].as_array().unwrap();
    for (function, iterator, refused) in expected {
        // The function, or a closure in it.
        let item = found.iter().find(|item| {
            let path = item["path"].as_str().unwrap();
            path.strip_prefix(&function)
                .is_some_and(|rest| rest.is_empty() || rest.starts_with(':'))
        });
        let reason = item.map(|item| item["reason"].as_str().unwrap());
        match refused {
            None => assert_eq!(reason, None, "{iterator}"),
            Some(text) => {
                assert!(
                    reason.is_some_and(|reason| reason.contains(text)),
                    "{iterator}: {reason:?}"
                );
            }
        }
    }
}

/// A move of an item is a typed copy, also of a union, which the model copies
/// as Rust does.
#[test]
fn iterators_move_items_that_hold_a_union() {
    captured(
        "union_items",
        r#"
        #[derive(Clone, Copy)] pub union U { pub a: u8, pub b: u16 }
        #[derive(Clone, Copy)] pub struct S(pub U);
        pub fn vec(v: Vec<S>) { for _ in v {} }
        pub fn array(v: [S; 2]) { for _ in v {} }
        pub fn drained(v: &mut Vec<S>) { v.drain(..); }
        pub fn collected(v: &[S]) -> Vec<S> { v.iter().copied().collect() }
        pub fn extended(v: &mut Vec<S>, w: &[S]) { v.extend(w.iter().copied()) }
        pub fn borrowed(v: &[S]) -> usize { let mut n = 0; for _ in v { n ^= 1; } n }
        "#,
    );
}

/// The rules for the locals of a body hold for those of the library bodies that
/// replace its calls, too. Here a `Map` has a raw pointer next to a reference.
#[test]
fn refuses_a_replaced_call_that_adds_a_raw_pointer() {
    let source = |steps: &str| {
        format!(
            "pub fn selected(v: &[Vec<u8>]) -> usize {{
                 let mut n = 0;
                 for x in v.iter(){steps} {{ n ^= x as usize; }}
                 n
             }}"
        )
    };
    captured("lengths", &source(".map(Vec::len)"));
    let steps = ".map(Vec::as_ptr).map(<*const u8>::is_null)";
    let fixture = Capture::new(source(steps).as_bytes());
    let out = fixture.selected_command().arg("--panic=abort").output().unwrap();
    assert_refused(steps, &fixture, &out, "body mixes reference and raw-pointer locals");
}

/// An iterator may cross a call of a captured function, whose checks of
/// arguments and results follow the slice in it.
#[test]
fn iterators_cross_calls_of_captured_functions() {
    captured(
        "crossing",
        r#"
        pub struct Rows<'a> { pub left: std::slice::Iter<'a, u16>, pub at: usize }
        pub fn make(v: &[u16]) -> std::slice::Iter<'_, u16> { v.iter() }
        pub fn take(i: std::slice::Iter<'_, u16>) -> usize { i.len() }
        pub fn step<'a>(i: &mut std::slice::Iter<'a, u16>) -> Option<&'a u16> { i.next() }
        pub fn left(i: &std::slice::Iter<'_, u16>, j: &&mut std::slice::Iter<'_, u16>) -> usize {
            i.len() ^ (**j).len()
        }
        pub fn start(r: &core::ops::Range<usize>, s: &&core::ops::Range<usize>) -> usize {
            r.start ^ s.start
        }
        pub fn rows(v: &[u16]) -> Rows<'_> { Rows { left: make(v), at: 0 } }
        pub fn row<'a>(r: &mut Rows<'a>) -> Option<&'a u16> { r.at ^= 1; step(&mut r.left) }
        pub fn odd(v: &[u16]) -> impl Iterator<Item = &u16> { v.iter().filter(|x| **x & 1 == 1) }
        pub fn counted(v: &[u16]) -> std::iter::Enumerate<std::slice::Iter<'_, u16>> {
            v.iter().enumerate()
        }
        pub fn chunks(v: &[u16]) -> std::slice::ChunksExact<'_, u16> { v.chunks_exact(2) }
        pub fn both(v: &[u16]) -> usize {
            let mut n = chunks(v).len();
            for (i, x) in counted(v) { n ^= i ^ *x as usize; }
            n
        }
        "#,
    );
}

#[test]
fn refuses_what_would_show_or_lose_the_state_of_an_iterator() {
    for (name, source, expected) in [
        (
            "owned-argument",
            "pub fn selected(i: std::vec::IntoIter<u8>) -> usize { i.len() }",
            "holds an iterator that owns its items",
        ),
        (
            "owned-result",
            "pub fn selected(v: Vec<u8>) -> std::vec::IntoIter<u8> { v.into_iter() }",
            "holds an iterator that owns its items",
        ),
        (
            "drain-in-an-argument",
            "pub fn selected(i: std::iter::Rev<std::vec::Drain<'_, u8>>) { drop(i) }",
            "holds an iterator that owns its items",
        ),
        (
            "array-in-a-result",
            "pub fn selected(v: [u8; 2]) -> impl Iterator<Item = u8> { v.into_iter().map(|x| x ^ 1) }",
            "holds an iterator that owns its items",
        ),
        // Nothing drops the items that an array iterator has left.
        (
            "array-of-vectors",
            "pub fn selected(v: [Vec<u8>; 2]) -> usize { v.into_iter().count() }",
            "iterating over an array of std::vec::Vec<u8, std::alloc::Global> by value is unsupported",
        ),
        (
            "array-of-items-with-a-drop-impl",
            "pub struct Loud(pub u8);\n\
             impl Drop for Loud { fn drop(&mut self) {} }\n\
             pub fn selected(v: [Loud; 2]) -> usize { v.into_iter().count() }",
            "iterating over an array of Loud by value is unsupported",
        ),
        (
            "array-from-the-back",
            "pub fn selected(v: [u8; 2]) -> Option<u8> { v.into_iter().next_back() }",
            "next_back",
        ),
        (
            "size-of-value",
            "pub fn selected(v: &[u8]) -> usize { std::mem::size_of_val(&v.iter()) }",
            "size_of_val",
        ),
        // Such an argument could have any count or width. A result has one that
        // the library has made, so
        // `iterators_cross_calls_of_captured_functions` returns some.
        (
            "counted-argument",
            "pub fn selected(i: std::iter::Enumerate<std::slice::Iter<u8>>) -> usize {\n\
                 let mut n = 0; for (k, _) in i { n ^= k } n\n\
             }",
            "whose count or width the checks of arguments do not limit",
        ),
        (
            "chunks-in-an-argument",
            "pub fn selected(i: std::slice::ChunksExact<u8>) -> u8 {\n\
                 let mut n = 0; for c in i { n ^= c[0] } n\n\
             }",
            "whose count or width the checks of arguments do not limit",
        ),
        (
            "array-behind-a-reference",
            "pub fn selected(a: &[u8; 4]) -> u8 { let mut n = 0; for x in a { n ^= x } n }",
            "for &'a [T; N]>::into_iter`",
        ),
        (
            "remaining-slice",
            "pub fn selected(v: &[u8]) -> usize { v.iter().as_slice().len() }",
            "as_slice",
        ),
        (
            "skip-after-enumerate",
            "pub fn selected(v: &[u8]) -> usize { v.iter().enumerate().skip(1).count() }",
            "access to the private state of an iterator",
        ),
        // The library counts zero-sized items in an address.
        (
            "zero-sized-items",
            "pub fn selected(v: Vec<()>) -> usize { v.into_iter().count() }",
            "iterating over a `Vec` of () by value is unsupported",
        ),
        (
            "zero-sized-drain",
            "pub fn selected(v: &mut Vec<()>) { v.drain(..); }",
            "draining a `Vec` of () is unsupported",
        ),
        (
            "inclusive-drain",
            "pub fn selected(v: &mut Vec<u8>) { v.drain(1..=2); }",
            "invalid CoreCall Iterator { op: VecDrain }",
        ),
        // The library may build the new `Vec` in the buffer of the old one.
        (
            "collect-in-place",
            "pub fn selected(v: Vec<u8>) -> Vec<u8> { v.into_iter().map(u8::reverse_bits).collect() }",
            "FromIterator",
        ),
        // The size hint of a flat map is a guess, which the capacity shows.
        (
            "collect-a-guess",
            "pub fn selected(v: &[Option<u8>]) -> Vec<u8> { v.iter().flatten().copied().collect() }",
            "FromIterator",
        ),
        (
            "unlisted-adapter",
            "pub fn selected(v: &[u8]) -> usize { v.iter().step_by(2).count() }",
            "unsupported type: std::iter::StepBy",
        ),
    ] {
        let fixture = Capture::new(source.as_bytes());
        let out = fixture.selected_command().arg("--panic=abort").output().unwrap();
        assert_refused(name, &fixture, &out, expected);
    }
}

/// The other models have no rules for the new iterators and operations.
#[test]
fn only_the_sequential_model_has_adapters() {
    for (name, source, expected) in [
        (
            "adapter",
            "pub fn selected(v: &[u8]) -> usize { v.iter().rev().count() }",
            "unsupported type: std::iter::Rev",
        ),
        (
            "array",
            "pub fn selected(v: [u8; 2]) -> usize { v.into_iter().count() }",
            "unsupported type: std::array::IntoIter",
        ),
        (
            "owned",
            "pub fn selected(v: Vec<u8>) -> usize { v.into_iter().count() }",
            "unsupported type: std::vec::IntoIter",
        ),
        (
            "drain",
            "pub fn selected(v: &mut Vec<u8>) { v.drain(0..1); }",
            "unsupported type: std::vec::Drain",
        ),
    ] {
        for mode in ["--experimental-tree-borrows", "--concurrent"] {
            let fixture = Capture::new(source.as_bytes());
            let out = fixture.selected_command().args(["--panic=abort", mode]).output().unwrap();
            assert_refused(name, &fixture, &out, expected);
        }
    }
    // Tree Borrows has a rule of its own for a reference to a range.
    let source = b"pub fn selected(r: &core::ops::Range<usize>) -> usize { r.start }";
    let fixture = Capture::new(source);
    let out = fixture.selected_command().arg("--concurrent").output().unwrap();
    assert_refused("reference-to-a-range", &fixture, &out, "Range { elem");
}

/// No valid store through a mutable borrow of a reference in an enum changes
/// the variant. Only the sequential model relies on that for a wide reference,
/// or for one in a struct (`Trusted.MirSemantics.nicheFieldOnlySequentialV2`).
/// Tree Borrows has the borrow of a thin reference, and concurrent programs do
/// not have the types.
#[test]
fn only_the_sequential_model_borrows_a_wide_reference_in_an_enum() {
    let capture = |item: &str, access: &str, mode: Option<&str>| {
        let source = format!(
            "pub struct S<'a>(pub &'a u8);\n\
             pub fn selected(r: &mut Result<{item}, ()>) -> usize {{\n\
                 match r {{ Ok(x) => {access}, Err(_) => 0 }}\n\
             }}"
        );
        let fixture = Capture::new(source.as_bytes());
        let out = fixture.selected_command().arg("--panic=abort").args(mode).output().unwrap();
        (fixture, out)
    };
    let (thin, wide, holder) =
        (("&u8", "**x as usize"), ("&[u8]", "x.len()"), ("S", "*x.0 as usize"));
    for (item, access) in [thin, wide, holder] {
        let (fixture, out) = capture(item, access, None);
        assert!(out.status.success(), "{item}: {}\n{}", stdout(&out), stderr(&out));
        compile_captured_lean_if_trusted_sources_present(&fixture.output.join("Captured.lean"));
        let (fixture, out) = capture(item, access, Some("--concurrent"));
        assert_refused(item, &fixture, &out, "Profile v2");
    }
    let tree_borrows = Some("--experimental-tree-borrows");
    let (fixture, out) = capture(thin.0, thin.1, tree_borrows);
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    compile_captured_lean_if_trusted_sources_present(&fixture.output.join("Captured.lean"));
    for (item, access) in [wide, holder] {
        let (fixture, out) = capture(item, access, tree_borrows);
        assert_refused(item, &fixture, &out, "mutable borrow through a downcast");
    }
}
