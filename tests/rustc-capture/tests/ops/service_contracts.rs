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
