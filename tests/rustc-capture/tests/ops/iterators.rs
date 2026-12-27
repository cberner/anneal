// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use crate::{common::*, targets::captured_with_core};

// A shared borrow for size_hint and a mutable one for next must
// agree with the owned cursor at either pointer width.
#[test]
fn range_vectors_use_the_target_sized_iterator_at_every_call() {
    let source = r#"
        pub fn hint(v: Vec<core::ops::Range<usize>>) -> usize {
            v.into_iter().size_hint().0
        }
        pub fn sum(v: Vec<core::ops::Range<usize>>) -> usize {
            let mut n = 0;
            for i in v { n ^= i.start; }
            n
        }
    "#;
    for target in ["x86_64-unknown-linux-gnu", "i686-unknown-linux-gnu"] {
        if anneal_testkit::skips_without_std(&sysroot(), target, "iterating over a Vec of ranges") {
            continue;
        }
        let fixture = crate::targets::captured_for(target, source);
        let lean = fixture.lean_source();
        for (op, n) in [("vecIntoIter", 2), ("sizeHint", 1), ("vecNext", 1)] {
            let call = format!("(Trusted.MirAst.CoreCallOp.iterator .{op})");
            assert_eq!(lean.matches(&call).count(), n, "{target}: {lean}");
        }
        compile_captured_lean_if_trusted_sources_present(&fixture.output.join("Captured.lean"));
    }
}

// An adapter must not change the representation of another cursor of
// the same type, even inside the same function.
#[test]
fn ordinary_owned_cursors_keep_shared_and_mutable_borrows() {
    let fixture = Capture::new(
        br#"
        use core::ops::Range;
        type Pair = (Range<usize>, Range<usize>);
        pub struct Page(pub u64, pub u64);
        type Bound = (Page, Vec<u8>);

        pub fn pairs(v: Vec<Pair>) -> usize {
            let mut it = v.into_iter();
            let n = it.size_hint().0;
            match it.next() { Some((r, _)) => n ^ r.start, None => n }
        }
        pub fn bounds(v: Vec<Bound>) -> usize {
            let mut it = v.into_iter();
            let n = it.size_hint().0;
            match it.next() { Some((_, bytes)) => n ^ bytes.len(), None => n }
        }
        pub fn last(v: Vec<Pair>) -> usize {
            let it = v.into_iter();
            let n = it.size_hint().0;
            let moved = it;
            n ^ moved.rev().next().unwrap().0.start
        }
        pub fn both(x: Vec<Pair>, y: Vec<Pair>) -> usize {
            let it = x.into_iter();
            let n = it.size_hint().0;
            let mut moved = it;
            let z = match moved.next() { Some((r, _)) => n ^ r.start, None => n };
            z ^ y.into_iter().rev().next().unwrap().0.start
        }
        pub fn mapped(v: Vec<Bound>) -> Option<usize> {
            v.into_iter().map(|(_, b)| b.len()).next()
        }
        pub fn children(v: Vec<Bound>) -> (usize, Vec<(Page, u128, Option<Vec<u8>>)>) {
            let it = v.into_iter();
            let n = it.size_hint().0;
            let moved = it;
            (n, moved.map(|(page, key)| (page, 0u128, Some(key))).collect())
        }
        "#,
    );
    let out = fixture
        .command()
        .args(["--select=pairs", "--select=bounds", "--select=last"])
        .args(["--select=both", "--select=mapped", "--select=children", "--panic=abort"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    let lean = fixture.lean_source();
    for (op, count) in [("vecIntoIter", 4), ("sizeHint", 5), ("vecNext", 4)] {
        let call = format!("(Trusted.MirAst.CoreCallOp.iterator .{op})");
        assert_eq!(lean.matches(&call).count(), count, "{op}");
    }
    assert_eq!(lean.matches("CoreCallOp.vecIntoIterNextBack ").count(), 2);
    assert_eq!(lean.matches("CallVia.collectMap").count(), 1);
    compile_captured_lean_if_trusted_sources_present(&fixture.output.join("Captured.lean"));
}

// The inline mapper has a mutable receiver. Binding the closure
// first gives it a shared receiver, which entry collection cannot call.
#[test]
fn entry_collection_checks_the_mapper_receiver() {
    let src = br#"
        use std::collections::VecDeque;
        use std::ops::Range;
        type Pair = (Range<usize>, Range<usize>);
        pub struct Buffer { pairs: VecDeque<Pair>, data: Vec<u8> }
        impl Buffer {
            pub fn inline(&self) -> usize {
                self.pairs.iter()
                    .map(|(k, v)| (&self.data[k.clone()], &self.data[v.clone()]))
                    .collect::<Vec<_>>().len()
            }
            pub fn bound(&self) -> usize {
                let f = |p: &Pair| (&self.data[p.0.clone()], &self.data[p.1.clone()]);
                self.pairs.iter().map(f).collect::<Vec<_>>().len()
            }
        }
    "#;
    for (method, scan) in [("inline", false), ("bound", false), ("bound", true)] {
        let fixture = Capture::new(src);
        let mut cmd = fixture.command();
        cmd.args(["--experimental-tree-borrows", "--panic=abort"])
            .arg(format!("--select=Buffer::{method}"));
        if scan {
            cmd.arg("--report-unsupported");
        }
        let out = cmd.output().unwrap();
        if method == "inline" {
            assert!(out.status.success(), "{out:?}");
            assert_eq!(fixture.lean_source().matches("CallVia.collectMap").count(), 1);
        } else {
            assert_eq!(out.status.code(), Some(1), "{out:?}");
            let failure = status(&out);
            let reason = "entry collection requires a mutable mapper receiver";
            let message = failure["unsupported"][0]["reason"].as_str().unwrap();
            assert!(message.ends_with(reason), "{failure}");
            if scan {
                assert_eq!(failure["report"]["by_reason"][reason], 1, "{failure}");
            }
            fixture.assert_no_capture_artifacts();
        }
    }
}

// Both profiles can return the private map. The loan in its closure
// covers the exact 56-byte owner, including both the deque and the Vec.
#[test]
fn entry_map_checks_the_owner_layout() {
    for layout in ["", "#[repr(C)]", "#[repr(align(16))]"] {
        let source = format!(
            r#"
            use std::collections::VecDeque;
            use std::ops::Range;
            type Pair = (Range<usize>, Range<usize>);
            {layout}
            pub struct Buffer {{ pairs: VecDeque<Pair>, data: Vec<u8> }}
            impl Buffer {{
                pub fn entries(&self) -> impl Iterator<Item = (&[u8], &[u8])> {{
                    self.pairs.iter()
                        .map(|(k, v)| (&self.data[k.clone()], &self.data[v.clone()]))
                }}
            }}
            "#
        );
        for tb in [false, true] {
            let fixture = Capture::new(source.as_bytes());
            let mut cmd = fixture.command();
            cmd.args(["--select=Buffer::entries", "--panic=abort"]);
            if tb {
                cmd.arg("--experimental-tree-borrows");
            }
            let out = cmd.output().unwrap();
            if layout == "#[repr(align(16))]" {
                assert_eq!(out.status.code(), Some(1), "{out:?}");
                let failure = status(&out);
                assert_eq!(failure["unsupported"][0]["path"], "Buffer::entries", "{failure}");
                let reason = failure["unsupported"][0]["reason"].as_str().unwrap();
                assert!(reason.contains("vec_deque::Iter"), "{failure}");
                fixture.assert_no_capture_artifacts();
            } else {
                assert!(out.status.success(), "{out:?}");
                assert_eq!(fixture.lean_source().matches("CoreCallOp.sliceMap").count(), 1);
            }
        }
    }
}

// A selected factory retains its callback body even without a caller
// or a collection. Only Tree Borrows checks the arity of that return
// slot and requires a mutable mapper receiver at body admission.
#[test]
fn standalone_entry_factories_check_both_bodies() {
    let src = br#"
        use std::collections::VecDeque;
        use std::ops::Range;
        type Pair = (Range<usize>, Range<usize>);
        pub struct Buffer { pairs: VecDeque<Pair>, data: Vec<u8> }
        impl Buffer {
            pub fn extra(&self, _: usize) -> impl Iterator<Item = (&[u8], &[u8])> {
                self.pairs.iter()
                    .map(|(k, v)| (&self.data[k.clone()], &self.data[v.clone()]))
            }
            pub fn shared(&self) -> impl Iterator<Item = (&[u8], &[u8])> {
                let f = |p: &Pair| (&self.data[p.0.clone()], &self.data[p.1.clone()]);
                self.pairs.iter().map(f)
            }
        }
    "#;
    for (method, reason) in [
        ("extra", "entry map factory requires exactly one argument"),
        ("shared", "outside the Profile v3 Tree Borrows type fragment"),
    ] {
        for tb in [false, true] {
            let fixture = Capture::new(src);
            let mut cmd = fixture.command();
            cmd.arg(format!("--select=Buffer::{method}")).arg("--panic=abort");
            if tb {
                cmd.arg("--experimental-tree-borrows");
            }
            let out = cmd.output().unwrap();
            if tb {
                assert_eq!(out.status.code(), Some(1), "{out:?}");
                assert!(stdout(&out).contains(reason), "{out:?}");
                fixture.assert_no_capture_artifacts();
            } else {
                assert!(out.status.success(), "{out:?}");
                assert_eq!(fixture.manifest()["program"]["bodies"].as_array().unwrap().len(), 2);
            }
        }
    }
}

// Expanding the integer Option::or checks the sources of references
// in both bodies. The other or returns one of its shared inputs.
#[test]
fn range_fallback_keeps_its_reference_source_during_expansion() {
    let fixture = Capture::new(
        br#"
        use core::ops::Range;
        pub fn select<'a>(x: Option<&'a Range<usize>>, y: Option<&'a Range<usize>>)
            -> Option<&'a Range<usize>> { x.or(y) }
        pub fn expand(a: Option<u32>, b: Option<u32>) -> Option<u32> { a.or(b) }
        "#,
    );
    let out = fixture.command().args(["--scope=crate", "--panic=abort"]).output().unwrap();
    assert!(out.status.success(), "{out:?}");
    let lean = fixture.lean_source();
    assert!(lean.contains("CoreCallOp.optionOrRange"), "{lean}");
    assert!(lean.contains("TerminatorKind.switchInt"), "{lean}");
}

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

#[test]
fn tb_range_root_map_keeps_both_instantiated_closures() {
    // Isolate Btree::range_bounds' root projection. The real range also
    // constructs the cursor and clones a page resolver.
    let fixture = Capture::new(
        br#"
        #![no_std]
        pub mod tree_store {
            pub mod btree {
                use core::marker::PhantomData;
                #[derive(Clone, Copy)]
                pub struct PageNumber { region: u32, page_index: u32, page_order: u8 }
                #[derive(Clone, Copy)]
                pub struct BtreeHeader { root: PageNumber, checksum: u128, length: u64 }
                pub struct Btree<K, V> {
                    root: Option<BtreeHeader>,
                    _key_type: PhantomData<K>,
                    _value_type: PhantomData<V>,
                }
                impl<K, V> Btree<K, V> {
                    pub fn range_bounds(&self) -> Option<PageNumber> {
                        self.root.map(|x| x.root)
                    }
                }
            }
        }
        "#,
    );
    let mut cmd = fixture.command();
    cmd.args(["--experimental-tree-borrows", "--panic=abort"]);
    for ty in ["u64", "&[u8]"] {
        cmd.arg("--instantiate").arg(
            serde_json::json!({
                "path": "tree_store::btree::Btree::<K, V>::range_bounds",
                "args": [ty, ty],
            })
            .to_string(),
        );
    }
    let out = cmd.output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fixture.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    assert_eq!(manifest["selected"].as_array().unwrap().len(), 2);
    assert_eq!(bodies.len(), 4);
    for ty in ["u64", "&[u8]"] {
        let path = format!("rust-path-v1::tree_store::btree::Btree::<{ty}, {ty}>::range_bounds");
        let caller = bodies.iter().find(|b| b["identity"] == path).expect("range_bounds");
        let call = &caller["blocks"][0]["terminator"];
        assert_eq!(call["via"]["kind"], "option_map", "{caller}");
        let callee = call["callee"].as_u64().unwrap() as usize;
        assert_eq!(bodies[callee]["identity"], format!("{path}::{{closure#0}}"));
    }
    assert_eq!(fixture.lean_source().matches("CallVia.optionMap").count(), 2);
}

#[test]
fn tb_range_root_map_refuses_mixed_callbacks() {
    for src in [
        "pub struct H(usize); pub fn selected(x: Option<H>) -> Option<usize> {
            x.map(|h| h.0)
        }",
        "pub struct H(usize); pub fn selected(x: Option<usize>) -> Option<H> {
            x.map(|n| H(n))
        }",
        "pub struct H(u64); pub fn selected(x: Option<H>, n: u64) -> Option<H> {
            x.map(|h| H(h.0 + n))
        }",
        "pub struct H(u64); pub struct V(Vec<u64>);
         pub fn selected(x: Option<H>) -> Option<V> { x.map(|h| V(vec![h.0])) }",
        "pub struct H<'a>(&'a u64); pub fn selected(x: Option<H<'_>>) -> Option<H<'_>> {
            x.map(|h| h)
        }",
    ] {
        let fixture = Capture::new(src.as_bytes());
        let out = fixture.selected_command().arg("--experimental-tree-borrows").output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{src}: {out:?}");
        assert_eq!(status(&out)["status"], "unsupported", "{src}: {out:?}");
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn option_map_or_captures_a_static_callback_in_both_profiles() {
    // Btree::len. Keep a generic parent and check the concrete closure
    // reached from the selected instance.
    let src = br#"
        #![no_std]
        #[derive(Clone, Copy)]
        pub struct PageNumber { pub region: u32, pub page_index: u32, pub page_order: u8 }
        #[derive(Clone, Copy)]
        pub struct Header { pub root: PageNumber, pub checksum: u128, pub length: u64 }
        pub struct Tree<K> { pub root: Option<Header>, pub hint: K }
        impl<K> Tree<K> {
            pub fn len(&self) -> Result<u64, u8> {
                Ok(self.root.map_or(0, |x| x.length))
            }
        }
        pub fn selected(tree: &Tree<u64>) -> Result<u64, u8> { tree.len() }
    "#;
    for flags in [&[][..], &["--experimental-tree-borrows"][..]] {
        let fixture = Capture::new(src);
        let out = fixture.selected_command().args(flags).output().unwrap();
        assert!(out.status.success(), "{flags:?}: {}\n{}", stdout(&out), stderr(&out));
        let lean = fixture.lean_source();
        assert_eq!(lean.matches("CallVia.optionMapOr").count(), 1, "{lean}");
        let manifest = fixture.manifest();
        let bodies = manifest["program"]["bodies"].as_array().unwrap();
        assert!(
            bodies.iter().any(|b| {
                let name = b["identity"].as_str().unwrap();
                name.contains("len") && name.contains("{closure#0}")
            }),
            "{manifest}"
        );
    }
}

#[test]
fn option_map_or_rejects_captures_owners_and_other_outputs() {
    for flags in [&[][..], &["--experimental-tree-borrows"][..]] {
        for src in [
            "pub struct H(u64); pub fn selected(x: Option<H>, n: u64) -> u64 {
                x.map_or(0, |h| h.0 + n)
            }",
            "pub struct H(Vec<u8>); pub fn selected(x: Option<H>) -> u64 {
                x.map_or(0, |_| 3)
            }",
            "pub struct H(u8); pub fn selected(x: Option<H>) -> u8 {
                x.map_or(0, |h| h.0)
            }",
        ] {
            let fixture = Capture::new(src.as_bytes());
            let out = fixture.selected_command().args(flags).output().unwrap();
            // The default profile runs the body of `map_or` without the
            // contract.
            if flags.is_empty() {
                assert!(out.status.success(), "{src}: {out:?}");
                assert!(!fixture.lean_source().contains("CallVia.optionMapOr"), "{src}");
                continue;
            }
            assert_eq!(out.status.code(), Some(1), "{src}: {out:?}");
            assert_eq!(status(&out)["status"], "unsupported", "{src}: {out:?}");
            fixture.assert_no_capture_artifacts();
        }
    }
}

#[test]
fn tree_borrows_index_loops_capture_the_some_callback_and_fallback() {
    let fixture = Capture::new(
        br#"
        pub fn selected(v: Option<(usize, usize)>, fallback: usize) -> usize {
            let (lo, hi) = v.unwrap_or((fallback, fallback));
            let mut n = v.map(|(a, b)| b - a).unwrap_or_default();
            for i in lo..hi { n += i; }
            n
        }
        "#,
    );
    let out = fixture.selected_command().arg("--experimental-tree-borrows").output().unwrap();
    assert!(out.status.success(), "{out:?}");
    let lean = fixture.lean_source();
    for op in ["rangeIntoIter", "rangeNext", "optionFallback true", "optionFallback false"] {
        assert_eq!(lean.matches(&format!("CoreCallOp.{op}")).count(), 1, "{op}: {lean}");
    }
    let manifest = fixture.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    let callback = "selected::{closure#0}";
    assert!(bodies.iter().any(|body| body["identity"].as_str().unwrap().ends_with(callback)));
    assert_eq!(lean.matches("TerminatorKind.callVia\n").count(), 1);
    assert_eq!(lean.matches("CallVia.optionMap").count(), 1);
    assert!(!lean.contains("TerminatorKind.call\n"));
    assert!(!lean.contains("CoreCallOp.defaultVal"));
}

#[test]
fn tree_borrows_index_calls_stay_closed() {
    for (src, reason) in [
        (
            "pub fn selected(v: Option<usize>, n: usize) -> Option<usize> {
                v.map(move |i| i + n)
            }",
            "closure value escapes into a call",
        ),
        (
            "pub fn selected(v: Option<usize>) -> Option<bool> { v.map(|i| i == 0) }",
            "closure value escapes into a call",
        ),
        (
            "pub fn selected(v: Option<usize>) -> Option<usize> {
                v.and_then(|x| Some(x))
            }",
            "closure value escapes into a call",
        ),
        (
            "#[derive(Default)] pub struct User(usize);
             pub fn selected(v: Option<User>) -> User { v.unwrap_or_default() }",
            "unwrap_or_default",
        ),
        ("pub fn selected() { for _ in 0u32..5 {} }", "IntoIterator"),
        ("pub fn selected() { for _ in 1usize..=5 {} }", "RangeInclusive"),
    ] {
        let fixture = Capture::new(src.as_bytes());
        let out = fixture.selected_command().arg("--experimental-tree-borrows").output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{out:?}");
        assert!(stdout(&out).contains(reason), "{reason}: {out:?}");
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn tree_borrows_window_plan_keeps_the_predicate_and_borrowed_ranges() {
    let fixture = Capture::new(
        br#"
        pub fn selected(indices: &[usize]) -> usize {
            assert!(indices.windows(2).all(|pair| pair[0] < pair[1]));
            let mut ranges = Vec::with_capacity(indices.len());
            for &i in indices {
                ranges.push(i..i + 2);
            }
            let mut total = *indices.last().unwrap();
            let list: &[std::ops::Range<usize>] = &ranges;
            for r in list {
                total += r.clone().len();
            }
            total
        }
        "#,
    );
    let out = fixture.selected_command().arg("--experimental-tree-borrows").output().unwrap();
    assert!(out.status.success(), "{out:?}");
    let lean = fixture.lean_source();
    for (op, count) in [
        ("sliceWindows", 1),
        ("sliceIter", 2),
        ("sliceNext", 2),
        ("sliceLast", 1),
        ("vecWithCapacity", 1),
        ("vecPush", 1),
        ("vecDeref", 1),
        ("rangeClone", 1),
        ("rangeLen", 1),
    ] {
        assert_eq!(lean.matches(&format!("CoreCallOp.{op}")).count(), count, "{op}");
    }
    let manifest = fixture.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    assert!(
        bodies.iter().any(|b| b["identity"].as_str().unwrap().ends_with("selected::{closure#0}"))
    );
    assert_eq!(lean.matches("CallVia.windowsAll").count(), 1);
    assert!(!lean.contains("TerminatorKind.call\n"));
}

#[test]
fn tree_borrows_windows_only_allows_private_cursors_and_static_predicates() {
    check_window_refusals(&["--experimental-tree-borrows"]);
}

#[test]
fn sequential_windows_only_allows_private_cursors_and_static_predicates() {
    check_window_refusals(&["--panic=abort"]);
    let fixture =
        Capture::new(b"pub fn selected(s: &[usize]) -> bool { s.windows(2).all(|w| w[0] < w[1]) }");
    let out = fixture.selected_command().arg("--panic=unwind").output().unwrap();
    assert_refused("window unwind", &fixture, &out, "Windows::all requires panic=abort");
}

fn check_window_refusals(flags: &[&str]) {
    let sequential = !flags.contains(&"--experimental-tree-borrows");
    let unsupported = if sequential {
        "holds the private state of an iterator"
    } else {
        "unsupported slice iterator use"
    };
    // The sequential library expansion reaches the unsupported next
    // on a Windows cursor before the private-use check.
    let next = "invalid CoreCall SliceNext arguments";
    for (src, reason) in [
        (
            "pub fn selected(s: &[usize]) -> std::slice::Windows<'_, usize> { s.windows(2) }",
            "Windows",
        ),
        (
            "pub fn selected(s: &[usize]) -> usize { s.windows(2).count() }",
            if sequential { "unsupported core/alloc call" } else { unsupported },
        ),
        (
            "pub fn selected(s: &[usize], hi: usize) -> bool {
                 s.windows(2).all(|pair| pair[1] < hi)
             }",
            if sequential { next } else { "closure value escapes into a call" },
        ),
        (
            "fn p(_: &[usize]) -> bool { true }
             pub fn selected(s: &[usize]) -> bool { s.windows(2).all(p) }",
            if sequential { next } else { unsupported },
        ),
        ("pub fn selected(s: &[u32]) -> bool { s.windows(2).all(|p| p[1] > p[0]) }", "Windows"),
        (
            "pub fn selected(s: &[usize]) -> [usize; 3] {
                 unsafe { std::mem::transmute(s.windows(2)) }
             }",
            unsupported,
        ),
    ] {
        let fixture = Capture::new(src.as_bytes());
        let out = fixture.selected_command().args(flags).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{out:?}");
        assert!(stdout(&out).contains(reason), "{reason}: {out:?}");
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn tree_borrows_builder_keeps_both_borrows_and_the_map_body() {
    let fixture = Capture::new(
        br#"
        use std::borrow::Cow;
        pub fn selected(
            pairs: Vec<(&[u8], &[u8])>, keys: Vec<Cow<'_, [u8]>>, n: usize,
        ) -> usize {
            let mut total = keys.iter().take(n).map(|k| k.len() + 1).sum::<usize>();
            let key = keys[n].clone();
            let bytes: &[u8] = key.as_ref();
            for (k, v) in pairs {
                total += k.len() + v.len();
            }
            total + bytes.len()
        }
        "#,
    );
    let out = fixture
        .selected_command()
        .args(["--experimental-tree-borrows", "--overflow-checks"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    let lean = fixture.lean_source();
    for op in ["vecIntoIter", "vecIntoIterNext", "sliceTake", "sliceMap", "cowClone", "vecIndex"] {
        assert_eq!(lean.matches(&format!("CoreCallOp.{op} ")).count(), 1, "{op}");
    }
    assert!(lean.matches("CoreCallOp.cowAsBytes").count() >= 2);
    assert!(lean.contains("TerminatorKind.drop"));
    let manifest = fixture.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    assert!(
        bodies.iter().any(|b| b["identity"].as_str().unwrap().ends_with("selected::{closure#0}"))
    );
    assert_eq!(lean.matches("CallVia.mappedSum").count(), 1);
    assert!(!lean.contains("TerminatorKind.call\n"));
}

#[test]
fn sequential_index_sum_requires_one_shared_byte_view() {
    let source = r#"
        pub struct View<'a> { page: &'a [u8], bias: usize }
        impl View<'_> {
            fn at(&self, i: usize) -> usize { self.page[i] as usize + self.bias }
        }
        pub fn selected(a: &View, xs: &[usize]) -> usize {
            xs.iter().map(|&i| a.at(i)).sum()
        }
    "#;
    let good = Capture::new(source.as_bytes());
    let out =
        good.selected_command().args(["--panic=abort", "--overflow-checks"]).output().unwrap();
    assert!(out.status.success(), "{out:?}");
    let text = good.lean_source();
    for name in ["CoreCallOp.sliceIter", "CoreCallOp.sliceMap", "CallVia.mappedSum"] {
        assert_eq!(text.matches(name).count(), 1, "{name}");
    }
    assert_eq!(good.manifest()["program"]["bodies"].as_array().unwrap().len(), 3);

    let another = source.replace("xs: &[usize]", "xs: &[usize], b: &View");
    // A closure outside the single-reader sum contract can run in
    // the ordinary library loop. It must not use the specialized fold.
    for expanded in [
        source.replace("&'a [u8]", "&'a mut [u8]"),
        another.replace("a.at(i)", "a.at(i) + b.at(i)"),
    ] {
        let fixture = Capture::new(expanded.as_bytes());
        let out = fixture.selected_command().arg("--panic=abort").output().unwrap();
        assert!(out.status.success(), "{expanded}: {out:?}");
        let text = fixture.lean_source();
        assert!(!text.contains("CallVia.mappedSum"));
        assert!(text.contains("CoreCallOp.sliceNext"));
    }
    let escape = "borrowed index mapper escapes Map -> sum or extend";
    for (bad, needle) in [
        (source.replace(".sum()", ".count()"), escape),
        (source.replace("xs.iter()", "xs.iter().take(1)"), escape),
        (another.replace("b: &View", "_: &mut usize"), "invalid index mapper signature"),
    ] {
        let fixture = Capture::new(bad.as_bytes());
        let out = fixture.selected_command().arg("--panic=abort").output().unwrap();
        assert_unsupported_reason(&bad, &fixture, &out, needle);
    }
}

#[test]
fn mapped_sum_keeps_the_index_slice_and_borrowed_accessor() {
    let fixture = Capture::new(
        br#"
        pub struct Accessor<'a> { ends: &'a [usize] }
        impl Accessor<'_> {
            fn length_of_pairs(&self, start: usize, end: usize) -> usize {
                self.ends[end] - self.ends[start]
            }
            fn num_pairs(&self) -> usize { self.ends.len() - 1 }
        }
        pub fn selected(accessor: &Accessor<'_>, indexes: &[usize]) -> (usize, usize) {
            let cut: usize = indexes.iter().map(|&i| accessor.length_of_pairs(i, i + 1)).sum();
            let n = accessor.num_pairs();
            (n - indexes.len(), accessor.length_of_pairs(0, n) - cut)
        }
        "#,
    );
    let out = fixture
        .selected_command()
        .args(["--experimental-tree-borrows", "--overflow-checks"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    let lean = fixture.lean_source();
    for op in ["CoreCallOp.sliceIter", "CoreCallOp.sliceMap", "CallVia.mappedSum"] {
        assert_eq!(lean.matches(op).count(), 1, "{op}");
    }
    assert!(!lean.contains("CoreCallOp.sliceTake"));
    let manifest = fixture.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    for name in ["selected", "selected::{closure#0}", "length_of_pairs", "num_pairs"] {
        assert!(bodies.iter().any(|b| b["identity"].as_str().unwrap().ends_with(name)), "{name}");
    }
    assert_eq!(bodies.len(), 4);
}

#[test]
fn mapped_sum_refuses_other_environments_and_escapes() {
    for code in [
        "let f = |i: &usize| a.len(*i); f(&v[0])",
        "v.iter().map(|&i| a.len(i)).count()",
        "v.iter().map(|&i| a.len(i) + b.len(i)).sum()",
        "v.iter().take(1).map(|&i| a.len(i)).sum()",
        "v.iter().map(|&i| { b.0 += a.len(i); b.0 }).sum()",
    ] {
        let source = format!(
            "pub struct A(usize);
             impl A {{ fn len(&self, i: usize) -> usize {{ self.0 + i }} }}
             pub fn selected(a: &A, b: &mut A, v: &[usize]) -> usize {{ {code} }}"
        );
        let fixture = Capture::new(source.as_bytes());
        let out = fixture.selected_command().arg("--experimental-tree-borrows").output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{code}: {out:?}");
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn mapped_sum_distinguishes_instances_of_the_same_parent() {
    let fixture = Capture::new(
        br#"
        pub fn total<T>(v: Vec<std::borrow::Cow<'_, [u8]>>, n: usize) -> usize {
            v.iter().take(n).map(|k| k.len() + core::mem::size_of::<T>()).sum()
        }
        "#,
    );
    let out = fixture
        .command()
        .arg("--experimental-tree-borrows")
        .arg("--panic=abort")
        .arg("--instantiate")
        .arg(r#"{"path":"total","args":["u8"]}"#)
        .arg("--instantiate")
        .arg(r#"{"path":"total","args":["u64"]}"#)
        .output()
        .unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fixture.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    assert_eq!(manifest["selected"].as_array().unwrap().len(), 2);
    for ty in ["u8", "u64"] {
        let id = format!("rust-path-v1::total::<{ty}>::{{closure#0}}");
        assert!(bodies.iter().any(|b| b["identity"] == id), "{bodies:?}");
    }
    assert_eq!(fixture.lean_source().matches("CallVia.mappedSum").count(), 2);
}

#[test]
fn mapped_sum_inherits_the_callers_overflow_mode() {
    // The mapper contains no arithmetic. Only the sum can overflow.
    for checked in [false, true] {
        let fixture = Capture::new(
            br#"
            pub fn selected(v: Vec<std::borrow::Cow<'_, [u8]>>, n: usize) -> usize {
                v.iter().take(n).map(|k| k.len()).sum()
            }
            "#,
        );
        let mut cmd = fixture.selected_command();
        cmd.arg("--experimental-tree-borrows");
        if checked {
            cmd.arg("--overflow-checks");
        }
        let out = cmd.output().unwrap();
        assert!(out.status.success(), "{out:?}");
        let lean = fixture.lean_source();
        assert_eq!(lean.matches("CallVia.mappedSum").count(), 1);
        assert!(lean.contains(&format!("overflowChecks := {checked}")));
        // Preserve the source blocks. The contract handles addition.
        assert!(!lean.contains("BinOp.add"));
    }
}

#[test]
fn builder_adapters_are_private_and_only_fold_the_supported_chain() {
    for (src, reason) in [
        (
            "pub fn selected<'a>(v: Vec<(&'a [u8], &'a [u8])>)
                -> std::vec::IntoIter<(&'a [u8], &'a [u8])> { v.into_iter() }",
            "IntoIter",
        ),
        (
            "pub fn selected(v: Vec<(&[u8], &[u8])>) -> usize { v.into_iter().count() }",
            "unsupported slice iterator use",
        ),
        (
            "pub fn selected(v: Vec<(&[u8], &[u8])>) -> [usize; 4] {
                unsafe { std::mem::transmute(v.into_iter()) }
             }",
            "unsupported slice iterator use",
        ),
        (
            "pub fn selected(v: Vec<(&[u8], &mut [u8])>) {
                for (_, dst) in v { dst[0] = 0; }
             }",
            "IntoIter",
        ),
        (
            "pub fn selected(v: Vec<Cow<'_, [u8]>>, n: usize) -> usize {
                v.iter().take(n).map(|k| k.len() + n).sum()
             }",
            "closure",
        ),
        (
            "pub fn selected(v: Vec<Cow<'_, [u8]>>) -> usize {
                v.iter().take(1).map(|k| k.len()).count()
             }",
            "closure value escapes into a call",
        ),
        (
            "pub fn selected(v: Vec<Cow<'_, [u8]>>) -> usize {
                v.iter().map(|k| k.len()).sum()
             }",
            "closure",
        ),
        (
            "pub fn selected(v: Vec<Cow<'_, [u16]>>) -> usize {
                v.iter().take(2).map(|k| k.len()).sum()
             }",
            "Cow",
        ),
    ] {
        let source = format!("use std::borrow::Cow;\n{src}");
        let fixture = Capture::new(source.as_bytes());
        let out = fixture.selected_command().arg("--experimental-tree-borrows").output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{src}: {out:?}");
        assert!(stdout(&out).contains(reason), "{src}: {out:?}");
        fixture.assert_no_capture_artifacts();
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

/// The other profiles step a range over `usize` alone, so `Rev` of any other
/// range has no operation there and its type stays refused.
#[test]
fn refuses_other_reversed_integer_ranges_outside_the_default_profile() {
    let source = b"
        use std::iter::Rev;
        use std::ops::{Range, RangeInclusive};
        pub fn usize_half_open(_: Rev<Range<usize>>) {}
        pub fn half_open(_: Rev<Range<u32>>) {}
        pub fn inclusive(_: Rev<RangeInclusive<i16>>) {}
    ";
    let fixture = Capture::new(source);
    for mode in ["--experimental-tree-borrows", "--concurrent"] {
        let out = fixture.command().args(["--scope=crate", mode]).output().unwrap();
        let result = status(&out);
        assert_eq!(result["status"], "unsupported", "{mode}: {out:?}");
        let errors = result["unsupported"].as_array().unwrap();
        for (name, refused) in
            [("usize_half_open", false), ("half_open", true), ("inclusive", true)]
        {
            assert_eq!(
                errors.iter().any(|error| error["path"].as_str().unwrap().contains(name)),
                refused,
                "{mode} {name}: {errors:?}"
            );
        }
    }
}

/// `char` and `NonZero` implement `Step`, too, but the model steps integers
/// only, and by one. A `RangeFrom` never ends. No contract claims them.
#[test]
fn refuses_other_range_iterator_protocols() {
    let fixture = Capture::new(
        br#"
        pub fn a() { for _ in 'a'..'z' {} }
        pub fn b() { for _ in 'a'..='z' {} }
        pub fn c() { for _ in ('a'..'z').rev() {} }
        pub fn d() { for _ in 0usize.. {} }
        pub fn e() { for _ in 0u32.. {} }
        pub fn f(a: std::num::NonZero<u8>, b: std::num::NonZero<u8>) { for _ in a..b {} }
        pub fn g() { for _ in (0u32..9).step_by(2) {} }
        "#,
    );
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    let result = status(&out);
    assert_eq!(result["status"], "unsupported", "{out:?}");
    let errors = result["unsupported"].as_array().unwrap();
    for (name, needle) in [
        ("a", "Iterator for core::ops::range::Range<A>>::next"),
        ("b", "unsupported core/alloc call `core::ops::range::RangeInclusive::<Idx>::new`"),
        ("c", "DoubleEndedIterator for core::ops::range::Range<A>>::next_back"),
        ("d", "RangeFrom"),
        ("e", "Iterator for core::ops::range::RangeFrom<A>>::next"),
        ("f", "Iterator for core::ops::range::Range<A>>::next"),
        ("g", "unsupported type: std::iter::StepBy"),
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
    let manifest = fixture.manifest();
    let cursor = manifest["program"]["bodies"]
        .as_array()
        .unwrap()
        .iter()
        .flat_map(|body| body["local_tys"].as_array().unwrap())
        .find(|ty| ty["kind"] == "struct" && ty.get("lean_id").is_some())
        .expect("slice iterator with a distinct Lean id");
    let id = cursor["layout"]["id"].as_u64().unwrap() + (1_u64 << 32);
    assert_eq!(cursor["lean_id"], id);
    assert!(lean.contains(&format!("StructLayout.mk {id} ")));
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

#[test]
fn refuses_observable_slice_iterator_layout() {
    let fixture = Capture::new(
        br#"
        pub fn escapes(s: &[u8]) -> std::slice::Iter<'_, u8> { s.iter() }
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
    for (mode, refusals) in [
        (
            None,
            &[
                ("within", "which holds the private state of an iterator"),
                ("transmute", "which holds the private state of an iterator"),
                ("bytes", "which holds the private state of an iterator"),
                // No other chunk iterator or adapter shares the state of an
                // enumerated `ChunksExact`.
                ("twice", "enumerate::Enumerate"),
                ("zipped", "std::iter::Zip"),
                ("exclusive", "ChunksExactMut"),
                ("uneven", "std::slice::Chunks"),
            ][..],
        ),
        // The other modes do not let an iterator over bytes leave a function.
        // Tree Borrows has some iterators over other elements
        // (`tree_borrows_windows_only_allows_private_cursors_and_static_predicates`).
        (
            Some("--experimental-tree-borrows"),
            &[("escapes", "std::slice::Iter"), ("count", "ChunksExact")],
        ),
        (Some("--concurrent"), &[("escapes", "std::slice::Iter"), ("count", "ChunksExact")]),
    ] {
        let out = fixture.command().arg("--scope=crate").args(mode).output().unwrap();
        let result = status(&out);
        assert_eq!(result["status"], "unsupported", "{out:?}");
        let errors = result["unsupported"].as_array().unwrap();
        for (name, needle) in refusals {
            assert!(errors.iter().any(|item| {
                item["path"] == *name && item["reason"].as_str().unwrap().contains(needle)
            }), "{result}");
        }
        // The default profile captures the other two.
        if mode.is_none() {
            assert!(errors.iter().all(|e| e["path"] != "escapes" && e["path"] != "count"));
        }
        fixture.assert_no_capture_artifacts();
    }
}

/// The fields of the state of an iterator do not lie where the library has its
/// own. So no access whose address does not come from an operation on the
/// iterator may reach its bytes, whatever holds the iterator: a wrapper, a
/// struct, a tuple, an array, an enum, a `Vec`, a `Box`, a closure, a
/// `MaybeUninit`, a `ManuallyDrop`, a union, or a cell. Each function here
/// tries one way. If the name has a `>`, capture refuses the function after it,
/// which the one before it calls.
///
/// A body cannot even have a `Vec` of such structs that it could transmute:
/// `vec` is refused for its parameter, and `vec_made` for the call that makes
/// one.
///
/// The second reason of a case is that of the other two modes, and is for the
/// function that has the iterator. These models have the state of an iterator
/// only in a local of its own, or behind a reference. So nearly every reason is
/// the type of the iterator. Tree Borrows has the iterators of three functions,
/// and refuses the use of one that is not an operation.
#[test]
fn no_program_gets_to_the_bytes_of_an_iterator() {
    const TREE_BORROWS: &str = "--experimental-tree-borrows";
    const EIGHT: &str = "unsupported type: std::array::IntoIter<u8, 8_usize>";
    const MANY: &str = "unsupported type: std::array::IntoIter<u8, 32_usize>";
    const SLICE: &str = "unsupported type: std::slice::Iter<'{erased}, u8>";
    const STATE: &str = "which holds the private state of an iterator";
    const POINTER: &str = "a raw-pointer local and the private state of an iterator";
    const MIXED: &str = "body mixes reference and raw-pointer locals";
    const TYPE: &str = "is outside the Profile v2";
    const OWNER: &str = "holds an iterator that owns its items";
    const CLOSURE: &str = "closure value escapes";
    let types = r#"
        use std::{array::IntoIter as A, cell::*, mem::{self, *}, ptr, rc::Rc, slice::{self, Iter}};
        #[repr(transparent)] pub struct W<T>(pub T);
        #[repr(C)] pub struct S { pub it: A<u8, 32>, pub n: usize }
        #[repr(C)] pub struct N { pub n: usize, pub it: A<u8, 32> }
        pub struct R<'a> { pub it: Iter<'a, u8>, pub n: usize }
        #[repr(C, u8)] pub enum E { I(A<u8, 8>), W([usize; 3]) }
        pub union U { pub it: ManuallyDrop<A<u8, 8>>, pub w: [usize; 3] }
        pub union V<'a> { pub it: ManuallyDrop<Iter<'a, u8>>, pub w: [usize; 2] }
        pub struct P { pub p: *const S }
        macro_rules! s { () => { S { it: [7u8; 32].into_iter(), n: 1 } } }
        macro_rules! n { () => { N { n: 1, it: [7u8; 32].into_iter() } } }
        pub fn at(p: *const usize, i: usize) -> usize { unsafe { *p.wrapping_sub(i) } }
        unsafe extern "Rust" { pub safe fn external_body(it: &mut Iter<'_, u8>) -> usize; }
    "#;
    let cases = [
        // A `transmute` of a wrapper, a struct, an array, an enum, and a tuple.
        ("wrap", STATE, EIGHT, "() -> [usize; 3] { unsafe { transmute(W([7u8; 8].into_iter())) } }"),
        ("unwrap", STATE, EIGHT, "(b: [usize; 3]) -> Option<u8> { let mut w: W<A<u8, 8>> = unsafe { transmute(b) }; w.0.next() }"),
        ("whole", STATE, MANY, "() -> [usize; 7] { unsafe { transmute(s!()) } }"),
        ("of_bytes", STATE, MANY, "(b: [u8; 56]) -> usize { let s: S = unsafe { transmute(b) }; s.n }"),
        ("array", STATE, SLICE, "(v: &[u8]) -> [usize; 4] { unsafe { transmute([v.iter(), v.iter()]) } }"),
        ("array_of_structs", STATE, MANY, "() -> [usize; 14] { unsafe { transmute([s!(), s!()]) } }"),
        ("option", STATE, SLICE, "(v: &[u8]) -> [usize; 2] { unsafe { transmute(Some(v.iter())) } }"),
        ("option_of_struct", STATE, MANY, "() -> [usize; 8] { unsafe { transmute(Some(s!())) } }"),
        ("tuple", STATE, MANY, "() -> [usize; 8] { unsafe { transmute((s!(), 1usize)) } }"),
        ("variant", STATE, EIGHT, "() -> [usize; 4] { unsafe { transmute(E::I([7u8; 8].into_iter())) } }"),
        ("of_variant", STATE, EIGHT, "(b: [usize; 4]) -> Option<u8> { match unsafe { transmute(b) } { E::I(mut it) => it.next(), _ => None } }"),
        ("closure", CLOSURE, CLOSURE, "() -> [usize; 6] { let s = s!(); let c = move || s.it.len(); unsafe { transmute(c) } }"),
        ("vec", OWNER, MANY, "(v: Vec<S>) -> Vec<[usize; 7]> { unsafe { transmute(v) } }"),
        ("vec_made", "VecNew", MANY, "() -> Vec<[usize; 7]> { let v: Vec<S> = Vec::new(); unsafe { transmute(v) } }"),
        // A reference and a slice.
        ("by_ref", STATE, SLICE, "(v: &[u8]) -> usize { let it = v.iter(); let r: &[usize; 2] = unsafe { transmute(&it) }; r[0] }"),
        ("of_ref", STATE, SLICE, "(b: &mut [usize; 2]) -> bool { let it: &mut Iter<'static, u8> = unsafe { transmute(b) }; it.next().is_some() }"),
        ("swapped", STATE, SLICE, "(v: &[u8], b: &mut [usize; 2]) { let mut a = v.iter(); mem::swap(unsafe { transmute::<&mut Iter<'_, u8>, &mut [usize; 2]>(&mut a) }, b) }"),
        ("elements", TYPE, SLICE, "(v: &[Iter<u8>]) -> usize { let b: &[[usize; 2]] = unsafe { transmute(v) }; b[0][0] }"),
        ("aligned", TYPE, SLICE, "(v: &[R<'_>]) -> usize { unsafe { v.align_to::<usize>() }.1[0] }"),
        ("copied", "transmute_copy", MANY, "() -> [u8; 56] { let s = s!(); unsafe { transmute_copy(&s) } }"),
        // A `MaybeUninit`, a `ManuallyDrop`, a union, and a cell.
        ("uninit", STATE, EIGHT, "() -> [usize; 3] { unsafe { transmute(MaybeUninit::new([7u8; 8].into_iter())) } }"),
        ("of_uninit", STATE, EIGHT, "(b: [usize; 3]) -> Option<u8> { let m: MaybeUninit<A<u8, 8>> = unsafe { transmute(b) }; unsafe { m.assume_init() }.next() }"),
        ("uninit_pointer", MIXED, MANY, "() -> usize { let m = MaybeUninit::new(s!()); unsafe { *(m.as_ptr() as *const usize) } }"),
        ("zeroed", STATE, EIGHT, "() -> Option<u8> { let mut it: A<u8, 8> = unsafe { mem::zeroed() }; it.next() }"),
        ("manual", STATE, EIGHT, "(b: [usize; 3]) -> usize { let mut m: ManuallyDrop<A<u8, 8>> = unsafe { transmute(b) }; let mut a = [7u8; 8].into_iter(); mem::swap(&mut a, &mut m); a.len() }"),
        ("manual_pointer", POINTER, MANY, "() -> usize { let m = ManuallyDrop::new(s!()); unsafe { *(&raw const m as *const usize) } }"),
        ("union_read", STATE, EIGHT, "() -> usize { let u = U { it: ManuallyDrop::new([7u8; 8].into_iter()) }; unsafe { u.w[0] } }"),
        ("union_make", "the bytes of Union", EIGHT, "(b: [usize; 3]) -> usize { let _u = U { w: b }; 1 }"),
        ("union_param", TYPE, SLICE, "(u: V<'_>) -> usize { unsafe { u.w[0] } }"),
        // A constant.
        ("constant_union", "a constant that holds the private state of an iterator", EIGHT, "() -> usize { const C: U = U { w: [0; 3] }; constant_taken(C) } fn constant_taken(u: U) -> usize { unsafe { u.w[0] } }"),
        ("constant>constant::C", "unsupported constant type std::array::IntoIter<u8", EIGHT, "() -> [usize; 3] { const C: A<u8, 8> = unsafe { transmute([0usize; 3]) }; unsafe { transmute(C) } }"),
        ("cell", "UnsafeCell<std::slice::Iter", SLICE, "(v: &[u8]) -> usize { let c = UnsafeCell::new(v.iter()); unsafe { *(c.get() as *const usize) } }"),
        // A raw pointer to all of it, in a body that makes it or only has it.
        ("read", MIXED, MANY, "(s: &S) -> [u8; 56] { unsafe { ptr::read(s as *const S as *const [u8; 56]) } }"),
        ("read_local", POINTER, MANY, "() -> [u8; 56] { let s = s!(); unsafe { ptr::read(&raw const s as *const [u8; 56]) } }"),
        ("make", POINTER, MANY, "(b: [u8; 56]) -> usize { let s = unsafe { ptr::read(&raw const b as *const S) }; s.n }"),
        ("bytes", MIXED, MANY, "() -> u8 { let s = s!(); let b = unsafe { slice::from_raw_parts(&raw const s as *const u8, 56) }; b[0] }"),
        ("only_const", POINTER, MANY, "(p: *const S) -> usize { unsafe { *(p as *const usize) } }"),
        ("only_mut", POINTER, MANY, "(p: *mut S) -> usize { unsafe { *(p as *mut usize) } }"),
        ("only_field", POINTER, MANY, "(h: P) -> usize { unsafe { *(h.p as *const usize) } }"),
        ("only_box", MIXED, MANY, "() -> usize { let p = Box::into_raw(Box::new(s!())); unsafe { *(p as *const usize) } }"),
        ("only_passed", POINTER, MANY, "(p: *const S) -> usize { at(p as *const usize, 0) }"),
        ("generic>generic_bytes::<S>", POINTER, MANY, "(a: usize) -> usize { generic_bytes::<S>(a) } fn generic_bytes<T>(a: usize) -> usize { unsafe { *(a as *const T as *const usize) } }"),
        ("address", POINTER, MANY, "() -> usize { let s = s!(); let a = (&raw const s) as usize; unsafe { *(a as *const usize) } }"),
        ("array_pointer", POINTER, MANY, "() -> usize { let a = [s!(), s!()]; unsafe { *(&raw const a as *const usize) } }"),
        ("option_pointer", POINTER, MANY, "() -> usize { let o = Some(s!()); unsafe { *(&raw const o as *const usize) } }"),
        ("tuple_pointer", POINTER, MANY, "() -> usize { let t = (s!(), 1u8); unsafe { *(&raw const t as *const usize) } }"),
        ("closure_pointer", CLOSURE, "of type *const Closure(", "() -> usize { let s = s!(); let c = move || s.it.len(); let n = unsafe { *(&raw const c as *const usize) }; n ^ c() }"),
        // A raw pointer to the field next to it.
        ("write", MIXED, SLICE, "(mut s: R<'_>) -> usize { unsafe { (&raw mut s.n).sub(1).write(3) }; s.it.len() }"),
        ("beside", POINTER, MANY, "() -> usize { let s = s!(); at(&raw const s.n, 6) }"),
        ("beside_in_tuple", POINTER, MANY, "() -> usize { let s = ([7u8; 32].into_iter(), 1usize); at(&raw const s.1, 6) }"),
        ("beside_in_array", POINTER, MANY, "() -> usize { let s = [s!(), s!()]; at(&raw const s[1].n, 6) }"),
        ("beside_in_option", MIXED, MANY, "() -> usize { let o = Some(s!()); match &o { Some(s) => at(&raw const s.n, 6), None => 0 } }"),
        ("beside_in_vec", MIXED, MANY, "() -> usize { let mut v = Vec::new(); v.push((s!(), 1usize)); at(&raw const v[0].1, 7) }"),
        ("beside_in_box", MIXED, MANY, "() -> usize { let b = Box::new(s!()); at(&raw const b.n, 6) }"),
        ("beside_in_closure>beside_in_closure::{closure#0}", MIXED, MANY, "() -> usize { let s = s!(); let c = move || at(&raw const s.n, 6); c() }"),
        ("beside_behind", POINTER, MANY, "(p: *const S) -> usize { unsafe { at(&raw const (*p).n, 6) } }"),
        // A reference to that field.
        ("ref_passed>ref_passed_sub", MIXED, MANY, "() -> usize { let s = s!(); ref_passed_sub(&s.n) } fn ref_passed_sub(r: &usize) -> usize { unsafe { *(r as *const usize).sub(6) } }"),
        ("ref_written>ref_written_add", MIXED, MANY, "() -> usize { let mut s = n!(); ref_written_add(&mut s.n); s.it.len() } fn ref_written_add(r: &mut usize) { unsafe { (r as *mut usize).add(1).write(9) } }"),
        ("ref_coerced", MIXED, MANY, "() -> usize { let s = s!(); at(&s.n, 6) }"),
        ("ref_widened", "unsupported cast Transmute", MANY, "() -> usize { let s = n!(); let r: &[usize; 7] = unsafe { transmute(&s.n) }; r[3] }"),
        ("ref_to_slice", MIXED, MANY, "() -> usize { let s = n!(); let r = unsafe { slice::from_raw_parts(&s.n, 7) }; r[3] }"),
        // An iterator in shared memory, in a static, and across an `await`.
        ("shared", "unsupported type: std::rc::Rc<", "unsupported type: std::rc::Rc<", "(v: &[u8]) -> usize { let it = Rc::new(v.iter()); unsafe { *(Rc::as_ptr(&it) as *const usize) } }"),
        ("thread>LOCAL", "unsupported constant type std::thread::LocalKey<", CLOSURE, "() -> bool { LOCAL.with(|it| it.borrow_mut().next().is_some()) } thread_local! { static LOCAL: RefCell<Iter<'static, u8>> = RefCell::new([7u8].iter()); }"),
        ("held", "unsupported type: Coroutine", "unsupported type: Coroutine", "(v: &'static [u8]) -> usize { let f = async move { let mut it = v.iter(); std::future::ready(()).await; it.next().is_some() }; size_of_val(&f) }"),
        // A function without a body.
        ("external>external_body", "which an external function may not take", SLICE, "(v: &[u8]) -> usize { let mut it = v.iter(); external_body(&mut it) }"),
    ];
    let cases = cases.map(|(name, needle, other, f)| {
        let (name, refused) = name.split_once('>').unwrap_or((name, name));
        (name, refused, needle, other, f)
    });
    let functions: String =
        cases.iter().map(|(name, _, _, _, f)| format!("pub fn {name}{f}\n")).collect();
    let fixture = Capture::new(format!("{types}{functions}").as_bytes());
    for mode in [None, Some(TREE_BORROWS), Some("--concurrent")] {
        let mut command = fixture.command();
        command.args(["--scope=crate", "--assume-stub=external_body"]).args(mode);
        let out = command.output().unwrap();
        let result = status(&out);
        assert_eq!(result["status"], "unsupported", "{out:?}");
        let errors = result["unsupported"].as_array().unwrap();
        for (name, refused, needle, other, _) in cases {
            let (path, needle) = match (mode, name) {
                (None, _) => (refused, needle),
                (Some(TREE_BORROWS), "of_ref" | "swapped" | "external") => {
                    (name, "unsupported slice iterator use of")
                }
                // Only the instance for the struct has the iterator.
                (Some(_), "generic") => (refused, other),
                (Some(_), _) => (name, other),
            };
            let found = errors.iter().any(|error| {
                error["path"] == path && error["reason"].as_str().unwrap().contains(needle)
            });
            assert!(found, "{name} in {mode:?}: {needle:?} in {result}");
        }
        fixture.assert_no_capture_artifacts();
    }
}

/// The count of an `Enumerate` tells how many items it has given. Capture runs
/// a loop over `next` for its `fold` and `count`, which is only right if the
/// count does not overflow. So no function takes one, whose count could be
/// anything, or makes one from other bytes.
#[test]
fn no_function_takes_or_forges_the_count_of_an_enumerate() {
    const COUNT: &str = "holds an `Enumerate` or a `ChunksExact`";
    const STATE: &str = "which holds the private state of an iterator";
    const POINTER: &str = "a raw-pointer local and the private state of an iterator";
    let types = "
        use std::{iter::*, mem::{self, transmute}, ops::Range, slice::Iter};
        pub struct Held<'a> { pub it: Enumerate<Copied<Iter<'a, u8>>> }
        fn each(it: impl Iterator<Item = (usize, u8)>) -> usize {
            let mut s = 0;
            for (i, x) in it { s ^= i ^ x as usize; }
            s
        }
    ";
    let cases = [
        ("range", COUNT, "(it: Enumerate<Range<usize>>) -> usize { it.count() }"),
        ("rev", COUNT, "(it: Enumerate<Rev<Iter<'_, u8>>>) -> usize { it.count() }"),
        ("borrowed", COUNT, "(it: &mut Enumerate<Range<usize>>) -> bool { it.next().is_some() }"),
        ("held", COUNT, "(s: &mut Held<'_>) -> bool { s.it.next().is_some() }"),
        ("wrapped", COUNT, "(_it: Fuse<Enumerate<Range<usize>>>) {}"),
        // The instance of `each` for this iterator, and the environment of a
        // closure.
        ("each", COUNT, "_byte(v: &[u8]) -> usize { each(v.iter().copied().rev().enumerate()) }"),
        ("closure", COUNT, "(n: usize) -> bool { let mut it = (0..n).enumerate(); let mut f = || it.next().is_some(); f() }"),
        ("of_words", STATE, "(b: [u64; 2]) -> usize { let it: Enumerate<Range<u32>> = unsafe { transmute(b) }; it.count() }"),
        ("to_words", STATE, "() -> [u64; 2] { unsafe { transmute((0..3u32).enumerate()) } }"),
        ("zeroed", STATE, "() -> usize { let it: Enumerate<Range<u32>> = unsafe { mem::zeroed() }; it.count() }"),
        ("pointed", POINTER, "() -> Enumerate<Range<u32>> { let mut it = (0..3u32).enumerate(); unsafe { (&raw mut it as *mut u64).add(1).write(9) }; it }"),
    ];
    let functions: String = cases.iter().map(|(name, _, f)| format!("pub fn {name}{f}\n")).collect();
    let fixture = Capture::new(format!("{types}{functions}").as_bytes());
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    let result = status(&out);
    let errors = result["unsupported"].as_array().unwrap();
    for (name, needle, _) in cases {
        let refused = errors.iter().any(|error| {
            let path = error["path"].as_str().unwrap();
            let own = path.split("::").next().unwrap() == name;
            own && error["reason"].as_str().unwrap().contains(needle)
        });
        assert!(refused, "{name}: {result}");
    }
    assert_eq!(errors.len(), cases.len(), "{result}");
    fixture.assert_no_capture_artifacts();
}

/// A caller can make every state of these adapters, so a function may take one.
/// The number in a `Skip` or a `Take` is the argument of a call, and a `Chain`
/// or a `Fuse` without an iterator has used it up. Of other iterators with a
/// number or an item of their own, capture has not even the type.
#[test]
fn a_function_takes_an_adapter_whose_states_a_caller_can_make() {
    let sum = "let mut s = 0; for x in it { s ^= *x as usize; } s";
    let refs = ["Skip", "Take", "Rev", "Fuse"].map(|name| format!("{name}<Iter<'_, u8>>"));
    let refs = refs.iter().map(String::as_str).chain([
        "Chain<Iter<'_, u8>, Rev<Iter<'_, u8>>>",
        "option::Iter<'_, u8>",
    ]);
    let mut taken = String::from("use std::{iter::*, option, slice::*};\n");
    for (i, ty) in refs.enumerate() {
        taken += &format!("pub fn f{i}(it: {ty}) -> usize {{ {sum} }}\n");
    }
    taken += "
        pub fn copied(it: Copied<Iter<'_, u8>>) -> usize { total(it) }
        pub fn once(it: Once<u8>) -> usize { total(it) }
        pub fn mapped(v: &[u8]) -> usize { total(v.iter().map(|x| *x ^ 1)) }
        pub fn filtered(v: &[u8]) -> usize { total(v.iter().copied().filter(|x| *x != 1)) }
        pub fn flat(v: &[u8]) -> usize { total(v.iter().flat_map(|x| 0..*x)) }
        fn total(it: impl Iterator<Item = u8>) -> usize { let mut s = 0; for x in it { s ^= x as usize; } s }
    ";
    let out = Capture::new(taken.as_bytes()).command().arg("--scope=crate").output().unwrap();
    assert_eq!(status(&out)["status"], "captured", "{out:?}");

    let others = [
        "StepBy<Iter<'_, u8>>", "Peekable<Iter<'_, u8>>", "Chunks<'_, u8>", "ChunksMut<'_, u8>",
        "Windows<'_, u8>", "RChunksExact<'_, u8>", "Zip<Range<usize>, Range<usize>>",
        "Cycle<Iter<'_, u8>>", "SkipWhile<Range<u8>, fn(&u8) -> bool>",
        "TakeWhile<Range<u8>, fn(&u8) -> bool>", "RepeatN<u8>",
        "Successors<u8, fn(&u8) -> Option<u8>>", "Scan<Range<u8>, u8, fn(&mut u8, u8) -> Option<u8>>",
    ];
    let mut refused = String::from("use std::{iter::*, ops::Range, slice::*};\n");
    for (i, ty) in others.iter().enumerate() {
        refused += &format!("pub fn f{i}(_it: {ty}) {{}}\n");
    }
    let out = Capture::new(refused.as_bytes()).command().arg("--scope=crate").output().unwrap();
    let result = status(&out);
    let errors = result["unsupported"].as_array().unwrap();
    assert_eq!(errors.len(), others.len(), "{result}");
    for error in errors {
        assert!(error["reason"].as_str().unwrap().starts_with("unsupported type: std::"), "{error}");
    }
}

#[test]
fn captures_immediate_iterator_shaped_option_with_nested_references() {
    let fixture = Capture::new(
        br#"
        pub fn nested(x: &u8) -> usize {
            let v: Option<(usize, &&u8)> = Some((1, &x));
            match v { Some((i, p)) => i ^ (**p as usize), None => 0 }
        }
        "#,
    );
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert_eq!(status(&out)["status"], "captured", "{out:?}");
}

#[test]
fn rejects_iteration_over_nested_reference_elements() {
    let fixture = Capture::new(
        br#"
        pub fn nested(s: &[&u8]) -> usize {
            let mut n = 0;
            for (i, x) in s.iter().enumerate() { n ^= i ^ (**x as usize); }
            n
        }
        "#,
    );
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    let result = status(&out);
    assert_eq!(result["status"], "unsupported", "{out:?}");
    assert!(result["unsupported"][0]["reason"].as_str().unwrap().contains("slice"), "{result}");
    fixture.assert_no_capture_artifacts();
}

#[test]
fn byte_prefix_count_keeps_each_predicate_and_borrow() {
    let src = br#"
        #![no_std]
        pub fn same(left: &[u8], right: &[u8]) -> usize {
            left.iter().zip(right).take_while(|(x,y)| x == y).count()
        }
        pub fn different(left: &[u8], right: &[u8]) -> usize {
            left.iter().zip(right).take_while(|(x,y)| x != y).count()
        }
        "#;
    for flags in [&[][..], &["--experimental-tree-borrows"][..]] {
        let fixture = Capture::new(src);
        let out = fixture
            .command()
            .args(flags)
            .args(["--panic=abort", "--overflow-checks"])
            .args(["--select=same", "--select=different"])
            .output()
            .unwrap();
        assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
        let manifest = fixture.manifest();
        let bodies = manifest["program"]["bodies"].as_array().unwrap();
        assert_eq!(bodies.len(), 4);
        assert!(bodies.iter().all(|b| b["is_external"] != true));
        for name in ["same", "different"] {
            let id = format!("rust-path-v1::{name}::{{closure#0}}");
            assert!(bodies.iter().any(|b| b["identity"] == id), "{bodies:?}");
        }
        let lean = fixture.lean_source();
        for op in ["sliceZip", "sliceTakeWhile"] {
            assert_eq!(lean.matches(&format!("CoreCallOp.{op}")).count(), 2, "{lean}");
        }
        assert_eq!(lean.matches("CallVia.prefixCount").count(), 2);
        for negate in ["false", "true"] {
            let op =
                format!("CoreCallOp.refIntPartialEq Trusted.MirAst.IntWidth.i8 false {negate}");
            assert_eq!(lean.matches(&op).count(), 1, "{lean}");
        }
    }
    let fixture = Capture::new(src);
    let out = fixture.command().args(["--panic=unwind", "--select=same"]).output().unwrap();
    assert_unsupported_reason(
        "unwinding count",
        &fixture,
        &out,
        "prefix count requires panic=abort",
    );
}

#[test]
fn byte_prefix_count_refuses_unsupported_adapters() {
    let nested = "holds a closure inside another type";
    // Expanding the general library loop in sequential mode can expose
    // the adapter before checking whether its closure escapes.
    let unsupported = "unsupported type: std::iter::TakeWhile";
    let moved = "closure value escapes through move";
    for (src, sequential, tree_borrows) in [
        (
            "pub fn selected(x: &&&u8) -> u8 { ***x }",
            "invalid byte prefix predicate",
            "triple byte reference outside a temporary",
        ),
        (
            "pub fn selected(l: &[u16], r: &[u16]) -> usize {
            l.iter().zip(r).take_while(|(x,y)| x == y).count()
        }",
            unsupported,
            nested,
        ),
        (
            "pub fn selected(l: &[u8], r: &[u8], n: u8) -> usize {
            l.iter().zip(r).take_while(|(x,_)| **x == n).count()
        }",
            unsupported,
            nested,
        ),
        (
            "pub fn selected(l: &[u8], r: &mut [u8]) -> usize {
            l.iter().zip(r).take_while(|_| true).count()
        }",
            unsupported,
            nested,
        ),
        (
            "pub fn selected(l: &[u8], r: &[u8]) -> usize {
            l.iter().zip(r).take_while(|_| true).take(1).count()
        }",
            unsupported,
            nested,
        ),
        (
            "pub fn selected(l: &[u8], r: &[u8]) -> bool {
            l.iter().zip(r).take_while(|_| true).next().is_some()
        }",
            "closure value escapes into a call",
            nested,
        ),
        (
            "pub fn selected<'a>(l: &'a [u8], r: &'a [u8])
            -> impl Iterator<Item=(&'a u8, &'a u8)> {
            l.iter().zip(r).take_while(|_| true)
        }",
            unsupported,
            nested,
        ),
        (
            "pub fn selected(l: &[u8], r: &[u8]) -> [usize; 7] {
            unsafe { core::mem::transmute(l.iter().zip(r).take_while(|_| true)) }
        }",
            moved,
            moved,
        ),
    ] {
        for (flags, reason) in
            [(&[][..], sequential), (&["--experimental-tree-borrows"][..], tree_borrows)]
        {
            let fixture = Capture::new(src.as_bytes());
            let out = fixture.selected_command().args(flags).arg("--panic=abort").output().unwrap();
            assert_unsupported_reason(&format!("{flags:?} {src}"), &fixture, &out, reason);
        }
    }
}

#[test]
fn collect_owned_keys_requires_the_sysroot_mapper_and_private_cursor() {
    let source = r#"
use std::borrow::Cow;
use std::sync::{Arc, atomic::AtomicBool};
pub struct Alloc { inner: Arc<usize>, count: usize }
pub struct Tracker { active: AtomicBool }
pub struct Buffer<'a> {
    children: Vec<(usize, u128)>,
    keys: Vec<Cow<'a, [u8]>>,
    a: &'a Alloc,
    b: &'a Tracker,
}
fn other(key: Cow<'_, [u8]>) -> Vec<u8> { key.into_owned() }
pub fn selected(b: Buffer<'_>) -> (Vec<(usize, u128)>, Vec<Vec<u8>>) {
    let values = b.keys.into_iter().map(Cow::into_owned).collect();
    (b.children, values)
}
"#;
    for flags in [&[][..], &["--experimental-tree-borrows"][..]] {
        let fixture = Capture::new(source.as_bytes());
        let out = fixture.selected_command().args(flags).arg("--panic=abort").output().unwrap();
        assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
        let bodies = fixture.manifest()["program"]["bodies"].as_array().unwrap().clone();
        assert_eq!(bodies.len(), 1);
        assert_ne!(bodies[0]["is_external"], true);
        let lean = fixture.lean_source();
        for op in ["vecIntoIter", "sliceMap", "vecCollectOwned"] {
            assert_eq!(lean.matches(&format!("CoreCallOp.{op}")).count(), 1, "{lean}");
        }
        assert!(lean.contains("MirTy.fnDef"), "{lean}");
        for (from, to) in [
            ("Cow::into_owned", "other"),
            ("Cow::into_owned", "|k| k.into_owned()"),
            ("Cow::into_owned", "Cow::into_owned as fn(_) -> _"),
            ("into_iter()", "into_iter().skip(1)"),
            ("let values", "let _p = &b.a; let values"),
            ("let values", "let _n = b.a.count; let values"),
        ] {
            let bad = source.replace(from, to);
            let fixture = Capture::new(bad.as_bytes());
            let out = fixture.selected_command().args(flags).arg("--panic=abort").output().unwrap();
            assert_eq!(out.status.code(), Some(1), "{flags:?} {to}: {out:?}");
            assert_eq!(status(&out)["status"], "unsupported", "{flags:?} {to}: {out:?}");
            fixture.assert_no_capture_artifacts();
        }
    }
}
