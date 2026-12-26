// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use crate::common::*;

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

#[test]
fn refuses_non_usize_range_iterator_protocol() {
    let fixture = Capture::new(
        br#"
        pub fn a() { for _ in 0u32..4 {} }
        pub fn b() { for _ in 0i64..=4 {} }
        pub fn c() { for _ in (0u16..4).rev() {} }
        pub fn d() { for _ in 0usize.. {} }
        "#,
    );
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    let result = status(&out);
    assert_eq!(result["status"], "unsupported", "{out:?}");
    let errors = result["unsupported"].as_array().unwrap();
    for (name, needle) in [
        ("a", "IntoIterator"),
        ("b", "RangeInclusive"),
        ("c", "std::iter::Rev"),
        ("d", "RangeFrom"),
    ] {
        assert!(errors.iter().any(|item| {
            item["path"] == name && item["reason"].as_str().unwrap().contains(needle)
        }), "{result}");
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
