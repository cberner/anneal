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
        assert!(bodies.iter().any(|b| {
            let name = b["identity"].as_str().unwrap();
            name.contains("len") && name.contains("{closure#0}")
        }), "{manifest}");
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
    for (src, reason) in [
        (
            "pub fn selected(s: &[usize]) -> std::slice::Windows<'_, usize> { s.windows(2) }",
            "Windows",
        ),
        (
            "pub fn selected(s: &[usize]) -> usize { s.windows(2).count() }",
            "unsupported slice iterator use",
        ),
        (
            "pub fn selected(s: &[usize], hi: usize) -> bool {
                 s.windows(2).all(|pair| pair[1] < hi)
             }",
            "closure value escapes into a call",
        ),
        (
            "fn p(_: &[usize]) -> bool { true }
             pub fn selected(s: &[usize]) -> bool { s.windows(2).all(p) }",
            "unsupported slice iterator use",
        ),
        ("pub fn selected(s: &[u32]) -> bool { s.windows(2).all(|p| p[1] > p[0]) }", "Windows"),
        (
            "pub fn selected(s: &[usize]) -> [usize; 3] {
                 unsafe { std::mem::transmute(s.windows(2)) }
             }",
            "unsupported slice iterator use",
        ),
    ] {
        let fixture = Capture::new(src.as_bytes());
        let out = fixture.selected_command().arg("--experimental-tree-borrows").output().unwrap();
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
/// only, and by one. A `RangeFrom` never ends, and a struct with the fields of
/// a range is not one.
#[test]
fn refuses_other_range_iterator_protocols() {
    let fixture = Capture::new(
        br#"
        pub fn a() { for _ in 'a'..'z' {} }
        pub fn b() { for _ in 'a'..='z' {} }
        pub fn c() { for _ in ('a'..'z').rev() {} }
        pub fn d() { for _ in 0usize.. {} }
        pub struct Pair { pub start: u32, pub end: u32 }
        impl Iterator for Pair {
            type Item = u32;
            fn next(&mut self) -> Option<u32> { None }
        }
        pub fn e(p: Pair) { for _ in p {} }
        pub fn f() { for _ in 0u32.. {} }
        pub fn g(a: std::num::NonZero<u8>, b: std::num::NonZero<u8>) { for _ in a..b {} }
        pub fn h() { for _ in (0u32..9).step_by(2) {} }
        "#,
    );
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    let result = status(&out);
    assert_eq!(result["status"], "unsupported", "{out:?}");
    let errors = result["unsupported"].as_array().unwrap();
    for (name, needle) in [
        ("a", "IntoIterator"),
        ("b", "unsupported core/alloc call `core::ops::range::RangeInclusive::<Idx>::new`"),
        ("c", "std::iter::Rev"),
        ("d", "RangeFrom"),
        ("e", "IntoIterator"),
        ("f", "IntoIterator"),
        ("g", "IntoIterator"),
        ("h", "unsupported type: std::iter::StepBy"),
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
        ("escapes", "std::slice::Iter"),
        ("transmute", "unsupported slice iterator use"),
        // Only `next` and `into_iter` consume an enumerated `ChunksExact`,
        // and no other chunk iterator or adapter shares its state.
        ("count", "unsupported slice iterator use"),
        ("bytes", "unsupported slice iterator use"),
        ("twice", "std::iter::Enumerate"),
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
    let fixture = Capture::new(
        br#"
        #![no_std]
        pub fn same(left: &[u8], right: &[u8]) -> usize {
            left.iter().zip(right).take_while(|(x,y)| x == y).count()
        }
        pub fn different(left: &[u8], right: &[u8]) -> usize {
            left.iter().zip(right).take_while(|(x,y)| x != y).count()
        }
        "#,
    );
    let out = fixture
        .command()
        .args(["--experimental-tree-borrows", "--panic=abort", "--overflow-checks"])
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
        let op = format!("CoreCallOp.refIntPartialEq Trusted.MirAst.IntWidth.i8 false {negate}");
        assert_eq!(lean.matches(&op).count(), 1, "{lean}");
    }
}

#[test]
fn byte_prefix_count_refuses_unsupported_adapters() {
    for src in [
        "pub fn selected(x: &&&u8) -> u8 { ***x }",
        "pub fn selected(l: &[u16], r: &[u16]) -> usize {
            l.iter().zip(r).take_while(|(x,y)| x == y).count()
        }",
        "pub fn selected(l: &[u8], r: &[u8], n: u8) -> usize {
            l.iter().zip(r).take_while(|(x,_)| **x == n).count()
        }",
        "pub fn selected(l: &[u8], r: &mut [u8]) -> usize {
            l.iter().zip(r).take_while(|_| true).count()
        }",
        "pub fn selected(l: &[u8], r: &[u8]) -> usize {
            l.iter().zip(r).take_while(|_| true).take(1).count()
        }",
        "pub fn selected(l: &[u8], r: &[u8]) -> bool {
            l.iter().zip(r).take_while(|_| true).next().is_some()
        }",
        "pub fn selected<'a>(l: &'a [u8], r: &'a [u8])
            -> impl Iterator<Item=(&'a u8, &'a u8)> {
            l.iter().zip(r).take_while(|_| true)
        }",
        "pub fn selected(l: &[u8], r: &[u8]) -> [usize; 7] {
            unsafe { core::mem::transmute(l.iter().zip(r).take_while(|_| true)) }
        }",
    ] {
        let fixture = Capture::new(src.as_bytes());
        let out = fixture.selected_command().arg("--experimental-tree-borrows").output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{src}: {out:?}");
        assert_eq!(status(&out)["status"], "unsupported", "{src}: {out:?}");
        fixture.assert_no_capture_artifacts();
    }
}
