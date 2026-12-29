// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! An observation is checked compiler data, independent of admission.

use serde_json::{Value, json};

use super::common::*;

const EXAMPLE: &str = "
    pub fn selected() -> u32 { 1 }
    pub fn helper<T: Copy>(x: T) -> T { x }
    pub fn call(x: u32) -> u32 { helper(x) }
    pub fn wrapper<T: Copy>(x: T) -> T { helper(x) }
    pub fn outer(x: u64) -> u64 { wrapper(x) }
    pub fn twice(x: u32) -> u32 { helper(helper(x)) }
    pub fn pair(x: u32, y: u64) -> (u32, u64) { (helper(x), helper(y)) }
    pub fn apply(mut f: impl FnMut(u32) -> u32) -> u32 {
        let mut nested = |x: u32| f(x);
        nested(2)
    }
    pub fn start(n: u32) -> u32 { apply(|x| n + x) }
";

fn request(items: Vec<Value>) -> Value {
    json!({
        "module": "MirEvidenceTest", "items": items,
        "sources": sha256_hex(EXAMPLE.as_bytes()), "sha256": "0".repeat(64),
    })
}

fn probe(fixture: &Capture, check: &Value) -> std::process::Output {
    fixture
        .selected_command()
        .arg("--panic=abort")
        .arg(format!("--check-mir={check}"))
        .output()
        .unwrap()
}

fn bind_digest(fixture: &Capture, check: &mut Value) {
    let first = probe(fixture, check);
    assert_refused("unchecked digest", fixture, &first, "MIR observation mismatch");
    let report = status(&first).to_string();
    let (_, digest) = report.split_once(", captured ").unwrap();
    let expected = digest.get(..64).unwrap();
    assert!(expected.bytes().all(|b| b.is_ascii_hexdigit()));
    check["sha256"] = json!(expected);
}

#[test]
fn mirrors_monomorphic_call_without_promoting_the_observation() {
    let fixture = Capture::new(EXAMPLE.as_bytes());
    let mut check = request(vec![json!({"label":"copy", "path":"helper", "caller":"call"})]);
    bind_digest(&fixture, &mut check);
    let changed = Capture::new(
        EXAMPLE.replace("-> u32 { helper(x) }", "-> u32 { helper(7u64) as u32 }").as_bytes(),
    );
    assert_refused(
        "different instance",
        &changed,
        &probe(&changed, &check),
        "MIR observation mismatch",
    );

    let out = probe(&fixture, &check);
    assert!(out.status.success(), "{} {}", stdout(&out), stderr(&out));
    let manifest = fixture.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    assert_eq!(bodies.len(), 1);
    assert!(bodies[0]["identity"].as_str().unwrap().ends_with("::selected"));
}

#[test]
fn resolves_a_nested_closure_and_a_selected_call_block() {
    let fixture = Capture::new(EXAMPLE.as_bytes());
    let mut check = request(vec![
        json!({"label":"forward", "path":"helper", "caller":"outer", "via":"wrapper"}),
        json!({"label":"filter", "path":"apply::{closure#0}", "caller":"start"}),
        json!({"label":"first", "path":"helper", "caller":"twice", "call_block":0}),
    ]);
    bind_digest(&fixture, &mut check);
    let changed = Capture::new(EXAMPLE.replace(" f(x);", " f(x + 1);").as_bytes());
    assert_refused(
        "changed inner closure",
        &changed,
        &probe(&changed, &check),
        "MIR observation mismatch",
    );
    let out = probe(&fixture, &check);
    assert!(out.status.success(), "{} {}", stdout(&out), stderr(&out));
    assert_eq!(fixture.manifest()["program"]["bodies"].as_array().unwrap().len(), 1);
}

#[test]
fn distinguishes_two_specializations_from_the_same_caller() {
    let fixture = Capture::new(EXAMPLE.as_bytes());
    let pair = |a: u32, b: u32| {
        request(vec![
            json!({"label":"narrow", "path":"helper", "caller":"pair", "call_block":a}),
            json!({"label":"wide", "path":"helper", "caller":"pair", "call_block":b}),
        ])
    };
    assert_refused(
        "same block under another label",
        &fixture,
        &probe(&fixture, &pair(0, 0)),
        "duplicate MIR observation binding",
    );

    let mut both = pair(0, 1);
    bind_digest(&fixture, &mut both);

    let mut swapped = pair(1, 0);
    swapped["sha256"] = both["sha256"].clone();
    assert_refused(
        "swapped specializations",
        &fixture,
        &probe(&fixture, &swapped),
        "MIR observation mismatch",
    );
    let out = probe(&fixture, &both);
    assert!(out.status.success(), "{} {}", stdout(&out), stderr(&out));
}

#[test]
fn an_implicit_block_cannot_repeat_an_explicit_site_across_modules() {
    let implicit = json!({"label":"auto", "path":"helper", "caller":"call"});
    let explicit = json!({"label":"site", "path":"helper", "caller":"call", "call_block":0});
    for (a, b) in [(&implicit, &explicit), (&explicit, &implicit)] {
        let fixture = Capture::new(EXAMPLE.as_bytes());
        let mut first = request(vec![a.clone()]);
        bind_digest(&fixture, &mut first);
        let mut second = request(vec![b.clone()]);
        second["module"] = json!("MirEvidenceOther");
        let out = fixture
            .selected_command()
            .arg("--panic=abort")
            .arg(format!("--check-mir={first}"))
            .arg(format!("--check-mir={second}"))
            .output()
            .unwrap();
        assert_refused(
            "same site in two modules",
            &fixture,
            &out,
            "duplicate MIR observation binding",
        );
    }
}

#[test]
fn rejects_missing_ambiguous_or_malformed_bindings() {
    let item = json!({"label":"entry", "path":"call"});
    for (check, reason) in [
        (request(vec![]), "nonempty item list"),
        (
            request(vec![json!({"label":"x", "path":"helper", "via":"wrapper"})]),
            "MIR observation wrapper requires a direct caller",
        ),
        (
            request(vec![json!({"label":"x", "path":"helper", "via":"wrapper", "caller":"twice"})]),
            "missing MIR observation call site",
        ),
        (
            request(vec![json!({"label":"x", "path":"helper", "call_block":0})]),
            "MIR observation block requires a direct caller",
        ),
        (
            request(vec![json!({"label":"x", "path":"helper", "caller":"twice", "call_block":99})]),
            "missing MIR observation call site",
        ),
        (
            request(vec![json!({"label":"x", "path":"apply::{closure#0}", "caller":"twice"})]),
            "missing MIR observation call site",
        ),
        (request(vec![json!({"label":"x", "path":"typo"})]), "missing MIR observation path"),
        (
            request(vec![json!({"label":"x", "path":"helper", "caller":"twice"})]),
            "ambiguous MIR observation call site",
        ),
        (
            request(vec![json!({"label":"x", "path":"helper", "caller":"selected"})]),
            "missing MIR observation call site",
        ),
        (
            request(vec![json!({"label":"x", "path":"call", "promoted":9})]),
            "missing MIR observation promotion",
        ),
        (request(vec![item.clone(), item]), "duplicate MIR observation binding"),
        (
            request(vec![
                json!({"label":"x", "path":"selected"}),
                json!({"label":"x", "path":"call"}),
            ]),
            "duplicate or malformed MIR observation",
        ),
        (
            request(vec![json!({"label":"x\nend", "path":"call"})]),
            "duplicate or malformed MIR observation",
        ),
    ] {
        let fixture = Capture::new(EXAMPLE.as_bytes());
        assert_refused(reason, &fixture, &probe(&fixture, &check), reason);
    }
}
