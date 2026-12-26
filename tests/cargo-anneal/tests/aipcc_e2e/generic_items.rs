// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Whole-crate verification of a crate with generic items.

use super::*;

/// `Level::level` has one instance, which `Low` inherits. Downstream crates can
/// instantiate `first` and `reinterpret`, which is unsound, and this crate does
/// not.
const GENERIC_CRATE_LIB: &str = "
trait Level { fn level() -> u64 { 3 } }
#[allow(dead_code)]
enum Low { A }
impl Level for Low {}
pub fn first<T: Copy>(a: T, _b: T) -> T { a }
pub fn reinterpret<S: Copy, D: Copy>(s: S) -> D { unsafe { core::mem::transmute_copy(&s) } }
pub fn zero() -> u64 { 0 }
";

#[test]
fn crate_receipt_names_the_verified_instances_and_the_generic_residual() {
    let (tools, dir) = (Tools::discover(), TempDir::new().unwrap());
    let (rust_dir, lean_dir) = (dir.path().join("rust"), dir.path().join("lean"));
    fs::create_dir_all(&rust_dir).unwrap();
    fs::create_dir_all(&lean_dir).unwrap();
    fs::write(rust_dir.join("lib.rs"), GENERIC_CRATE_LIB).unwrap();
    fs::write(lean_dir.join("Spec.lean"), AIPCC_SPEC).unwrap();
    fs::write(lean_dir.join("Proof.lean"), AIPCC_TWO_BODY_PROOF).unwrap();
    let request = json!({
        "schema_version": 1,
        "compilation": {
            "source_root": rust_dir.to_str().unwrap(),
            "crate_root": "lib.rs",
            "crate_name": "generic_items_demo",
            "edition": "2024",
            "target": "x86_64-unknown-linux-gnu",
            "cfg": [],
            "source_files": ["lib.rs"]
        },
        "scope": {"kind": "crate"},
        "proof": {
            "source_root": lean_dir.to_str().unwrap(),
            "sources": [
                {"module": "Spec", "path": "Spec.lean", "role": "specification"},
                {"module": "Proof", "path": "Proof.lean", "role": "proof"}
            ]
        }
    });
    let (receipt, output) = run_request(&tools, dir.path(), "generic-items", &request);
    assert_untainted_receipt("generic-items", &receipt, &output, "crate_verified");

    let census = receipt["census"].as_array().unwrap();
    let entry = |path: &str| census.iter().find(|item| item["path"] == path).unwrap().clone();
    let level = entry("Level::level");
    assert_eq!(level["selected"], true, "{level}");
    let instances = json!(["<Low as Level>::level"]);
    assert_eq!(level["generic"], json!({"instances": instances, "instantiable_downstream": false}));
    let residual = ["first", "reinterpret"].map(entry);
    for item in &residual {
        assert_eq!(item["selected"], false, "{item}");
        assert_eq!(item["generic"], json!({"instances": [], "instantiable_downstream": true}));
    }
    assert_eq!(receipt["unverified_generic_items"], json!(residual));
    let assumptions = receipt["assumptions"].as_array().unwrap();
    assert!(
        assumptions.iter().any(|assumption| {
            assumption.as_str().unwrap().contains("the 2 generic definition(s) in")
        }),
        "{assumptions:?}"
    );

    // A consumer that needs every instance has to ask for it.
    let path = dir.path().join("receipt.json");
    fs::write(&path, receipt.to_string()).unwrap();
    let inspect = |args: &[&str]| {
        let allow = "--allow-anneal-unstable=capture_alpha,mir_ast,mir_semantics";
        let mut command = Command::new(&tools.cli);
        let output = command.arg("inspect").arg(&path).arg(allow).args(args).output().unwrap();
        (output.status.code(), String::from_utf8_lossy(&output.stdout).into_owned())
    };
    let (code, report) = inspect(&[]);
    assert_eq!(code, Some(0), "{report}");
    let (code, report) = inspect(&["--require-crate-scope"]);
    assert_eq!(code, Some(1), "{report}");
    assert!(report.contains("leaves 2 generic item(s) unverified"), "{report}");
}
