// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Make the ordered proof reusable by a larger verification request.
//! Set ANNEAL_TEST_REDB_ORDERED_INPUTS to a new directory when running
//! verifies_pinned_redb_update. Reuse the selected unit in scope.json
//! with the same pinned redb build. The files in proof.json are relative
//! to this directory. The next verifier must recapture the unit and
//! check all the proofs again.

use std::{collections::BTreeMap, fs, io::Write, path::Path};

use serde_json::Value;
use sha2::{Digest, Sha256};

pub(crate) fn export(dir: &Path, request: &Value, audit: &Value) {
    if let Some(out) = std::env::var_os("ANNEAL_TEST_REDB_ORDERED_INPUTS") {
        save(dir, request, audit, Path::new(&out));
    }
}

fn save(dir: &Path, request: &Value, audit: &Value, out: &Path) {
    let proof = &request["proof"];
    assert_eq!(proof["theorem"], "Ordered.verify");
    assert_eq!(proof["theorem"], audit["theorem"]);
    assert_eq!(proof["source_root"], ".");
    let mut checked = BTreeMap::new();
    for item in audit["sources"].as_array().unwrap() {
        assert!(checked.insert(item["module"].as_str().unwrap(), item).is_none());
    }
    fs::create_dir(out).expect("ordered inputs require a new directory");
    for source in proof["sources"].as_array().unwrap() {
        let module = source["module"].as_str().unwrap();
        assert!(!module.is_empty() && module.bytes().all(|b| b.is_ascii_alphanumeric()));
        let filename = format!("{module}.lean");
        assert_eq!(source["path"], filename);
        let receipt = checked.remove(module).expect("missing ordered source");
        assert_eq!(source["role"], receipt["role"]);
        let bytes = fs::read(dir.join(&filename)).unwrap();
        assert_eq!(
            receipt["sourceSha256"],
            format!("{:x}", Sha256::digest(&bytes)),
            "changed ordered source {module}"
        );
        fs::File::create_new(out.join(filename)).unwrap().write_all(&bytes).unwrap();
    }
    // Publish the source list last. An incomplete export has no proof.json.
    let scope = fs::File::create_new(out.join("scope.json")).unwrap();
    serde_json::to_writer(scope, &request["scope"]).unwrap();
    let tmp = tempfile::NamedTempFile::new_in(out).unwrap();
    serde_json::to_writer(tmp.as_file(), proof).unwrap();
    tmp.persist_noclobber(out.join("proof.json")).unwrap();
}

fn fixture(dir: &Path) -> (Value, Value) {
    use serde_json::json;

    let source = "prelude\n";
    fs::write(dir.join("OrderedVerify.lean"), source).unwrap();
    fs::write(dir.join("OrderedVerify.olean"), b"artifact").unwrap();
    let request = json!({
        "scope": {"kind": "selected_unit", "roots": ["selected"]},
        "proof": {"source_root": ".", "theorem": "Ordered.verify",
            "sources": [{"module": "OrderedVerify", "path": "OrderedVerify.lean", "role": "proof"}]}
    });
    let audit = json!({
        "theorem": "Ordered.verify",
        "sources": [{"module": "OrderedVerify", "role": "proof",
            "sourceSha256": format!("{:x}", Sha256::digest(source))}]
    });
    (request, audit)
}

#[test]
fn ordered_inputs_only_include_requested_sources() {
    let root = tempfile::tempdir().unwrap();
    let out = root.path().join("inputs");
    let (request, audit) = fixture(root.path());
    save(root.path(), &request, &audit, &out);
    assert_eq!(fs::read_dir(&out).unwrap().count(), 3);
    assert_eq!(fs::read(out.join("OrderedVerify.lean")).unwrap(), b"prelude\n");
    for field in ["scope", "proof"] {
        let bytes = fs::read(out.join(format!("{field}.json"))).unwrap();
        assert_eq!(serde_json::from_slice::<Value>(&bytes).unwrap(), request[field]);
    }
}

#[test]
#[should_panic(expected = "ordered inputs require a new directory")]
fn ordered_inputs_refuse_reuse() {
    let root = tempfile::tempdir().unwrap();
    let (request, audit) = fixture(root.path());
    save(root.path(), &request, &audit, root.path());
}

#[test]
#[should_panic(expected = "changed ordered source OrderedVerify")]
fn ordered_inputs_check_source_identity() {
    let root = tempfile::tempdir().unwrap();
    let (request, audit) = fixture(root.path());
    fs::write(root.path().join("OrderedVerify.lean"), "changed").unwrap();
    save(root.path(), &request, &audit, &root.path().join("inputs"));
}
