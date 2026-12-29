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
    pub fn twice(x: u32) -> u32 { helper(helper(x)) }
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

#[test]
fn mirrors_monomorphic_call_without_promoting_the_observation() {
    let fixture = Capture::new(EXAMPLE.as_bytes());
    let mut check = request(vec![json!({"label":"copy", "path":"helper", "caller":"call"})]);
    let first = probe(&fixture, &check);
    assert_refused("unchecked digest", &fixture, &first, "MIR observation mismatch");
    let report = status(&first).to_string();
    let (_, digest) = report.split_once(", captured ").unwrap();
    let expected = digest.get(..64).unwrap();
    assert!(expected.bytes().all(|b| b.is_ascii_hexdigit()));
    check["sha256"] = json!(expected);

    let changed = Capture::new(EXAMPLE.replace("helper(x) }", "helper(7u64) as u32 }").as_bytes());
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
fn rejects_missing_ambiguous_or_malformed_bindings() {
    let item = json!({"label":"entry", "path":"call"});
    for (check, reason) in [
        (request(vec![]), "nonempty item list"),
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
