// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Service tokens are opaque. Each external operation needs a separate
//! declaration, even if another operation on the same token was selected.

use std::process::Output;

use crate::common::*;

const MODES: [&[&str]; 2] = [&[], &["--experimental-tree-borrows"]];

fn capture(source: &str, root: &str, flags: &[&str], stubs: &[&str]) -> (Capture, Output) {
    let fix = Capture::new(source.as_bytes());
    let mut cmd = fix.command();
    cmd.args(flags).args(["--panic=abort", "--select", root]);
    for stub in stubs {
        cmd.args(["--assume-stub", stub]);
    }
    let out = cmd.output().unwrap();
    (fix, out)
}

fn check_calls((fix, out): (Capture, Output), calls: &[&str]) {
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fix.manifest();
    let mut got = Vec::new();
    for body in manifest["program"]["bodies"].as_array().unwrap() {
        if body["is_external"] == true {
            assert!(body["blocks"].as_array().unwrap().is_empty());
            let identity = body["identity"].as_str().unwrap();
            got.push(identity.strip_prefix("rust-path-v1::").unwrap());
        }
    }
    let mut want = calls.to_vec();
    got.sort_unstable();
    want.sort_unstable();
    assert_eq!(got, want);
}

fn missing_calls(source: &str, root: &str, flags: &[&str], stubs: &[&str], calls: &[&str]) {
    for &missing in calls {
        let rest: Vec<_> = stubs.iter().copied().filter(|&s| s != missing).collect();
        let (fix, out) = capture(source, root, flags, &rest);
        assert_refused(missing, &fix, &out, missing);
    }
}

#[test]
fn shared_owner_cannot_also_be_a_service_loan() {
    const SOURCE: &str = r#"#![no_std]
extern crate alloc;
use alloc::sync::Arc;
use core::cell::UnsafeCell;
pub struct Owner(pub UnsafeCell<u64>);
pub fn track(_: &Owner, _: u64, _: &Owner) {}
pub fn selected(a: &Arc<Owner>) -> &Arc<Owner> { a }
"#;
    for flags in MODES {
        let (fix, out) = capture(SOURCE, "selected", flags, &["track", "shared::<Owner>::drop"]);
        assert_refused("ambiguous owner", &fix, &out, "Arc service conflicts");
    }
}

// The visible Rust path has the same spelling as a synthetic operation.
// The local item cannot also claim the shared-owner contract.
#[test]
fn shared_operation_cannot_authorize_a_local_method() {
    const SOURCE: &str = r#"#![no_std]
#![allow(non_camel_case_types)]
extern crate alloc;
use alloc::sync::Arc;
pub struct Owner(pub u64);
pub struct shared<T>(pub T);
impl shared<Owner> {
    pub fn clone(_: u64) -> u64 { 0 }
}
pub fn selected(owner: Arc<Owner>) -> Arc<Owner> { owner.clone() }
"#;
    for flags in MODES {
        let calls = ["shared::<Owner>::clone", "shared::<Owner>::drop"];
        let (fix, out) = capture(SOURCE, "selected", flags, &calls);
        assert_refused("shared owner", &fix, &out, "conflicts with a reserved snapshot operation");
    }
}

#[test]
fn shared_owner_is_not_a_byte_snapshot() {
    const SOURCE: &str = r#"#![no_std]
extern crate alloc;
use alloc::sync::Arc;
pub struct Owner(pub u64);
pub struct Other(pub u64);
pub fn selected(owner: Arc<Owner>) -> Arc<Owner> { owner.clone() }
pub fn wrong(owner: Arc<Other>) -> Arc<Other> { owner.clone() }
pub fn peek(owner: Arc<Owner>) -> u64 { owner.0 }
"#;
    let calls = ["shared::<Owner>::clone", "shared::<Owner>::drop"];
    for flags in MODES {
        check_calls(capture(SOURCE, "selected", flags, &calls), &calls);
        missing_calls(SOURCE, "selected", flags, &calls, &calls);
        for name in ["wrong", "peek"] {
            let (fix, out) = capture(SOURCE, name, flags, &calls);
            assert_refused(name, &fix, &out, "Arc");
        }
    }
}

#[test]
fn release_buffer_is_bound_to_the_queue_element() {
    const SOURCE: &str = r#"#![no_std]
extern crate alloc;
use alloc::vec::Vec;
use core::cell::UnsafeCell;
pub struct Queue<T>(UnsafeCell<T>);
pub struct Page(u64);
pub struct Other(u64);
pub fn release(_: &Queue<Vec<Page>>, _: &mut Vec<Page>) {}
pub fn selected(q: &Queue<Vec<Page>>, v: &mut Vec<Page>) { release(q, v) }
pub fn wrong(_: &Queue<Vec<Other>>) {}
pub fn peek(q: &Queue<Vec<Page>>) -> &UnsafeCell<Vec<Page>> { &q.0 }
"#;
    for flags in MODES {
        check_calls(capture(SOURCE, "selected", flags, &["release"]), &["release"]);
        let (fix, out) = capture(SOURCE, "wrong", flags, &["release"]);
        if flags.is_empty() {
            assert_refused("wrong", &fix, &out, "interior-mutable");
        } else {
            // Tree Borrows supports the plain UnsafeCell directly. The
            // declaration for Page must never turn Other into a handle.
            assert!(out.status.success(), "{}", stdout(&out));
            let src = fix.lean_source();
            assert!(src.contains("MirTy.struct_") && src.contains("MirTy.vec"));
            assert!(!src.contains("MirTy.opaqueHandle"));
        }
        let (fix, out) = capture(SOURCE, "peek", flags, &["release"]);
        assert_refused(
            "peek",
            &fix,
            &out,
            if flags.is_empty() { "UnsafeCell" } else { "OpaqueHandle" },
        );
    }
}

fn check_page_replacement((fix, out): (Capture, Output), field: Option<usize>) {
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fix.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    assert_eq!(bodies.len(), 2);
    assert_eq!(bodies[1]["identity"], "rust-path-v1::drop-glue::<Page>");
    let blocks = bodies[0]["blocks"].as_array().unwrap();
    let calls: Vec<_> =
        blocks.iter().map(|b| &b["terminator"]).filter(|t| t["kind"] == "call").collect();
    let [call] = calls.as_slice() else { panic!("expected one drop, got {calls:?}") };
    assert_eq!(call["callee"], 1);
    assert_eq!(call["args"][0]["kind"], "move");
    let next = usize::try_from(call["target"].as_u64().unwrap()).unwrap();
    let write = &blocks[next]["statements"][0];
    assert_eq!(write["kind"], "assign_place");
    assert_eq!(write["place"]["local"], 1);
    let slot = write["place"]["projection"].as_array().unwrap();
    assert_eq!(slot[0]["kind"], "deref");
    if let Some(i) = field {
        assert_eq!(slot.len(), 2);
        assert_eq!(slot[1]["kind"], "field");
        assert_eq!(slot[1]["index"], i);
    } else {
        assert_eq!(slot.len(), 1);
    }
    assert_eq!(write["value"]["operand"]["kind"], "move");
}

#[test]
fn replacing_a_cached_page_keeps_the_exact_field() {
    const SOURCE: &str = r#"#![no_std]
extern crate alloc;
use alloc::sync::Arc;
pub struct Page(Arc<[u8]>, u64);
pub struct Cache(Option<Page>, Option<Page>);
pub fn memory(p: &Page) -> &[u8] { &p.0 }
pub fn selected(dst: &mut Cache, new: Option<Page>) { dst.0 = new; }
"#;
    let stubs = ["memory", "drop-glue::<Page>"];
    for flags in MODES {
        check_page_replacement(capture(SOURCE, "selected", flags, &stubs), Some(0));
        let sibling = SOURCE.replace("dst.0", "dst.1");
        check_page_replacement(capture(&sibling, "selected", flags, &stubs), Some(1));
    }
}

#[test]
fn replacing_a_borrowed_leaf_drops_only_the_old_lease_before_the_store() {
    const SOURCE: &str = r#"#![no_std]
extern crate alloc;
use alloc::sync::Arc;
pub struct Page(Arc<[u8]>, u64);
pub struct Leaf(Page, usize, usize);
pub fn memory(p: &Page) -> &[u8] { &p.0 }
pub fn selected(dst: &mut Option<Leaf>, new: Option<Leaf>) { *dst = new; }
"#;
    let stubs = ["memory", "drop-glue::<Page>"];
    for flags in MODES {
        check_page_replacement(capture(SOURCE, "selected", flags, &stubs), None);
        let plain = SOURCE.replace("Option<Leaf>", "Leaf");
        check_page_replacement(capture(&plain, "selected", flags, &stubs), None);
        // A user destructor may observe its address. The transfer
        // used to drop a plain frame cannot stand in for that call.
        let observed =
            format!("{SOURCE}impl Drop for Leaf {{ fn drop(&mut self) {{ self.1 = self.2; }} }}");
        let (fix, out) = capture(&observed, "selected", flags, &stubs);
        assert_refused("observable drop", &fix, &out, "elaborated variant glue behind");
    }
}

#[test]
fn replacing_a_cursor_rejects_concrete_drop_fields() {
    const SOURCE: &str = r#"#![no_std]
extern crate alloc;
use alloc::{sync::Arc, vec::Vec};
pub struct Page(Arc<[u8]>, u64);
pub struct Leaf(Page, usize, usize);
pub struct Frame(Page, usize);
pub enum Hint { Normal, Read }
pub struct Root(u64);
impl Drop for Root { fn drop(&mut self) { self.0 = 0; } }
pub struct Cursor(Root, Vec<Frame>, Option<Leaf>, Page, Hint, bool, (), ());
pub fn memory(p: &Page) -> &[u8] { &p.0 }
pub fn root_bytes(_: &Root) -> &[u8] { &[] }
pub fn selected(dst: &mut Option<Cursor>, new: Option<Cursor>) { *dst = new; }
"#;
    let stubs =
        ["memory", "drop-glue::<Page>", "path::<Frame>::drop", "root_bytes", "drop-glue::<Root>"];
    for flags in MODES {
        let (fix, out) = capture(SOURCE, "selected", flags, &stubs);
        assert_refused("concrete root drop", &fix, &out, "elaborated variant glue behind");
    }
}

#[test]
fn path_emptiness_only_needs_the_registered_page_lease() {
    const SOURCE: &str = r#"#![no_std]
extern crate alloc;
use alloc::{sync::Arc, vec::Vec};
pub struct Page(Arc<[u8]>, u64);
pub struct Frame(Page, usize);
pub fn memory(p: &Page) -> &[u8] { &p.0 }
pub fn selected(path: &Vec<Frame>, _page: Page) -> bool { path.is_empty() }
"#;
    let lease = ["memory", "drop-glue::<Page>"];
    for flags in MODES {
        let (fix, out) = capture(SOURCE, "selected", flags, &lease);
        assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
        let op = if flags.is_empty() { "VecOp.isEmpty" } else { "CoreCallOp.vecIsEmpty" };
        assert!(fix.lean_source().contains(op), "missing {op}");
        check_calls((fix, out), &["drop-glue::<Page>"]);
        let (fix, out) = capture(SOURCE, "selected", flags, &lease[..1]);
        assert_refused("no lease drop", &fix, &out, "Arc<[u8]");
        let extra = SOURCE.replace(
            "Frame(Page, usize)",
            "Frame(Page, usize, *const core::sync::atomic::AtomicUsize)",
        );
        let (fix, out) = capture(&extra, "selected", flags, &lease);
        assert_refused("atomic outside the lease", &fix, &out, "Atomic<usize>");
    }
}

#[test]
fn every_path_cleanup_requires_the_lease_drop_contract() {
    const SOURCE: &str = r#"#![no_std]
extern crate alloc;
use alloc::{sync::Arc, vec::Vec};
pub struct Page(Arc<[u8]>, u64);
pub struct Frame(Page, usize);
pub fn memory(p: &Page) -> &[u8] { &p.0 }
pub fn selected(mut path: Vec<Frame>, n: usize, _page: Page) {
    path.truncate(n);
    path.clear();
}
"#;
    let calls = ["path::<Frame>::clear", "path::<Frame>::truncate", "path::<Frame>::drop"];
    let stubs = [&calls[..], &["memory", "drop-glue::<Page>"]].concat();
    for flags in MODES {
        check_calls(
            capture(SOURCE, "selected", flags, &stubs),
            &[&calls[..], &["drop-glue::<Page>"]].concat(),
        );
        missing_calls(SOURCE, "selected", flags, &stubs, &calls);
        let (fix, out) = capture(SOURCE, "selected", flags, &stubs[..4]);
        assert_refused("no lease drop", &fix, &out, "Arc<[u8]");
    }
}

#[test]
fn borrowed_index_contract_requires_the_same_key_and_value() {
    const SOURCE: &str = r#"#![no_std]
extern crate alloc;
use alloc::collections::BTreeMap;
#[derive(Eq, Ord, PartialEq, PartialOrd)]
pub struct Page(u64);
pub struct Other(u64);
pub fn selected<'a>(m: &'a BTreeMap<Page, Page>, k: &Page) -> Option<&'a Page> {
    m.get(k)
}
pub fn wrong<'a>(m: &'a BTreeMap<Page, Other>, k: &Page) -> Option<&'a Other> {
    m.get(k)
}
pub fn destroy(_: BTreeMap<Page, Page>) {}
pub fn raw(_: *const BTreeMap<Page, Page>) {}
pub struct Recursive(&'static BTreeMap<Recursive, Recursive>);
pub fn other_map(_: &BTreeMap<Recursive, Recursive>) {}
"#;
    let calls = ["index::<Page>::get"];
    for flags in MODES {
        check_calls(capture(SOURCE, "selected", flags, &calls), &calls);
        let (fix, out) = capture(SOURCE, "selected", flags, &[]);
        assert_refused("no index contract", &fix, &out, "BTreeMap");
        for (name, reason) in [
            ("wrong", "BTreeMap"),
            ("destroy", "ordered index only supports shared access"),
            ("raw", "OpaqueHandle"),
            ("other_map", "BTreeMap"),
        ] {
            let (fix, out) = capture(SOURCE, name, flags, &calls);
            assert_refused(name, &fix, &out, reason);
        }
    }
}

const QUEUE: &str = r#"#![no_std]
extern crate alloc;
use alloc::{sync::Arc, vec::Vec};
use core::{cell::UnsafeCell, fmt, marker::PhantomData, ops::{Deref, DerefMut},
    sync::atomic::AtomicBool};
pub struct Queue<T>(AtomicBool, UnsafeCell<T>);
pub struct Guard<'a, T>(&'a Queue<T>, PhantomData<*const ()>);
pub struct Poison<G>(G);
impl<G> fmt::Debug for Poison<G> {
    fn fmt(&self, _: &mut fmt::Formatter<'_>) -> fmt::Result { loop {} }
}
impl<T> Queue<T> {
    fn lock(&self) -> Result<Guard<'_, T>, Poison<Guard<'_, T>>> { loop {} }
}
impl<T> Deref for Guard<'_, T> {
    type Target = T;
    fn deref(&self) -> &Self::Target { loop {} }
}
impl<T> DerefMut for Guard<'_, T> {
    fn deref_mut(&mut self) -> &mut Self::Target { loop {} }
}
impl<T> Drop for Guard<'_, T> { fn drop(&mut self) {} }
pub struct Page(u64);
pub fn release(_: &Queue<Vec<Page>>, _: &mut Vec<Page>) {}
pub fn raw_queue(_: *const Arc<Queue<Vec<Page>>>) {}
pub fn raw_guard(_: *mut Guard<'_, Vec<Page>>) {}
pub fn selected(q: &Arc<Queue<Vec<Page>>>) {
    let owned = q.clone();
    let _v = &mut *owned.lock().unwrap();
}
"#;

// Follow the normal edges. A declared but unused destructor must not
// count as releasing the guard before the queue.
fn queue_calls(fix: &Capture, calls: &[&str]) {
    let manifest = fix.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    let blocks = bodies[0]["blocks"].as_array().unwrap();
    let mut pc = 0;
    let mut observed = Vec::new();
    for _ in 0..blocks.len() {
        let term = &blocks[pc]["terminator"];
        match term["kind"].as_str().unwrap() {
            "call" => {
                let id = usize::try_from(term["callee"].as_u64().unwrap()).unwrap();
                assert_eq!(bodies[id]["is_external"], true);
                let name = bodies[id]["identity"].as_str().unwrap();
                observed.push(name.strip_prefix("rust-path-v1::").unwrap());
            }
            "goto" => {}
            "ret" => {
                assert_eq!(observed, calls);
                return;
            }
            _ => panic!("unexpected queue terminator {term}"),
        }
        pc = usize::try_from(term["target"].as_u64().unwrap()).unwrap();
    }
    panic!("queue did not return");
}

#[test]
fn queue_contracts_do_not_authorize_one_another() {
    let calls = [
        "queue::<Queue, Page>::clone",
        "queue::<Queue, Page>::deref",
        "queue::<Queue, Page>::lock",
        "guard::<Guard, Page>::unwrap",
        "guard::<Guard, Page>::deref_mut",
        "guard::<Guard, Page>::drop",
        "queue::<Queue, Page>::drop",
    ];
    let stubs = [&calls[..], &["release"]].concat();
    for flags in MODES {
        let (fix, out) = capture(QUEUE, "selected", flags, &stubs);
        assert!(out.status.success(), "{}", stderr(&out));
        queue_calls(&fix, &calls);
        check_calls((fix, out), &calls);
        for name in ["raw_queue", "raw_guard"] {
            let (fix, out) = capture(QUEUE, name, flags, &stubs);
            assert_refused(name, &fix, &out, "OpaqueHandle");
        }
        missing_calls(QUEUE, "selected", flags, &stubs, &calls);
        let associated = QUEUE
            .replace("fn lock(&self)", "fn lock(_q: &Self)")
            .replace("owned.lock()", "Queue::lock(&owned)");
        let (fix, out) = capture(&associated, "selected", flags, &stubs);
        assert_refused("associated function", &fix, &out, "expected a lock method");
        let generic = QUEUE
            .replace("fn lock(", "fn lock<const N: usize>(")
            .replace("owned.lock()", "owned.lock::<0>()");
        let (fix, out) = capture(&generic, "selected", flags, &stubs);
        assert_refused("unbound method arguments", &fix, &out, "generic lock method");
        for (from, to, reason) in [
            ("PhantomData<*const ()>", "PhantomData<&'a T>", "service representation"),
            ("AtomicBool, UnsafeCell<T>", "u8, UnsafeCell<T>", "service representation"),
            ("Poison<G>(G)", "Poison<G>(G, u8)", "unexpected lock result"),
            ("type Target = T", "type Target = Vec<u8>", "unexpected vector"),
        ] {
            assert!(QUEUE.contains(from));
            let source = QUEUE.replace(from, to);
            let (fix, out) = capture(&source, "selected", flags, &stubs);
            assert_refused(from, &fix, &out, reason);
        }
    }
}
