// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use anneal_testkit::{ToolchainEnv, ToolchainMode};
use serde_json::Value;

use super::*;

const MODULE: &str = "MirEvidenceZero";
const EVIDENCE: &str = "module\nprelude\n";

fn fixture() -> (tempfile::TempDir, Value) {
    fixture_with_caller("")
}

fn fixture_with_caller(caller: &str) -> (tempfile::TempDir, Value) {
    let tmp = tempfile::tempdir().unwrap();
    let assets = repo_root().join("trusted/cargo-anneal/assets/scalar");
    for name in ["Spec.lean", "Proof.lean"] {
        fs::copy(assets.join(name), tmp.path().join(name)).unwrap();
    }
    let source = fs::read_to_string(assets.join("lib.rs")).unwrap() + caller;
    fs::write(tmp.path().join("lib.rs"), &source).unwrap();
    let mut request: Value =
        serde_json::from_slice(&fs::read(assets.join("request.json")).unwrap()).unwrap();
    let proof = &mut request["proof"];
    let path = format!("{MODULE}.lean");
    fs::write(tmp.path().join(&path), EVIDENCE).unwrap();
    proof["sources"].as_array_mut().unwrap().push(json!({
        "module": MODULE, "path": path, "role": "specification"
    }));
    let digest = sha256_bytes(source.as_bytes());
    proof["mir_observations"] = json!([{
        "module": MODULE,
        "items": [{"label": "zero", "path": "zero"}],
        "sources": sha256_bytes(format!("lib.rs\0{digest}").as_bytes()),
        "sha256": sha256_bytes(EVIDENCE.as_bytes()),
    }]);
    (tmp, request)
}

fn rejected(dir: &Path, request: &Value, phase: &str, reason: &str) -> String {
    let tools = ToolchainEnv::resolve(ToolchainMode::WorkspaceBuild {
        cli_bin: Some(env!("CARGO_BIN_EXE_anneal-audit-verify-test-bin").into()),
        capture_bin: None,
        auditor_bin: None,
    })
    .unwrap();
    let capture = tools.capture.expect("set ANNEAL_CAPTURE or build the workspace");
    fs::write(dir.join("request.json"), request.to_string()).unwrap();
    let out = Command::new(tools.cli.unwrap())
        .current_dir(dir)
        .args(["verify", "--format", "json", "--request", "request.json"])
        .arg("--sysroot")
        .arg(tools.sysroot)
        .arg("--lean")
        .arg(tools.lean)
        .arg("--capture")
        .arg(capture)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1), "{}", String::from_utf8_lossy(&out.stderr));
    let receipt: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(receipt["status"], "unsupported", "{receipt}");
    assert_eq!(receipt["phase"], phase, "{receipt}");
    let detail = receipt["detail"].as_str().unwrap();
    assert!(detail.contains(reason), "{detail}");
    detail.to_owned()
}

#[test]
fn requires_an_observation_for_each_evidence_module() {
    let (tmp, mut request) = fixture();
    request["proof"].as_object_mut().unwrap().remove("mir_observations");
    rejected(tmp.path(), &request, "proof", "missing MIR observation for MirEvidenceZero");
}

#[test]
fn binds_the_staged_specification_bytes() {
    let (tmp, mut request) = fixture();
    // Ask the actual compiler for the digest so the second invocation
    // passes capture. Only the staged Lean module still disagrees.
    let detail =
        rejected(tmp.path(), &request, "capture", "MIR observation mismatch in MirEvidenceZero");
    let (_, captured) = detail.split_once(", captured ").unwrap();
    let digest = captured.get(..64).expect("captured SHA-256 digest");
    assert!(digest.bytes().all(|b| b.is_ascii_hexdigit()));
    request["proof"]["mir_observations"][0]["sha256"] = json!(digest);
    rejected(
        tmp.path(),
        &request,
        "proof",
        "MIR observation must bind one exact specification module: MirEvidenceZero",
    );
}

#[test]
fn binds_the_staged_source_inventory() {
    let (tmp, request) = fixture();
    let source = tmp.path().join("lib.rs");
    // Rust semantics and the requested item stay unchanged.
    let text = fs::read_to_string(&source).unwrap();
    fs::write(source, format!("{text}\n")).unwrap();
    rejected(tmp.path(), &request, "request", "MIR observation source mismatch");
}

#[test]
fn rejects_a_repeated_call_block_even_under_a_new_label() {
    let (tmp, mut request) =
        fixture_with_caller("\npub fn pair() -> (u64, u64) { (zero(), zero()) }\n");
    request["proof"]["mir_observations"][0]["items"] = json!([
        {"label": "a", "path": "zero", "caller": "pair", "call_block": 0},
        {"label": "b", "path": "zero", "caller": "pair", "call_block": 0}
    ]);
    rejected(tmp.path(), &request, "capture", "duplicate MIR observation binding");
    // Different blocks reach the digest check even for the same callee.
    request["proof"]["mir_observations"][0]["items"][1]["call_block"] = json!(1);
    rejected(tmp.path(), &request, "capture", "MIR observation mismatch in MirEvidenceZero");
}

#[test]
fn an_unqualified_call_already_binds_its_only_block() {
    let (tmp, mut request) = fixture_with_caller("\npub fn single() -> u64 { zero() }\n");
    let implicit = json!({"label": "a", "path": "zero", "caller": "single"});
    let explicit = json!({"label": "b", "path": "zero", "caller": "single", "call_block": 0});
    for items in [json!([implicit, explicit]), json!([explicit, implicit])] {
        request["proof"]["mir_observations"][0]["items"] = items;
        rejected(tmp.path(), &request, "capture", "duplicate MIR observation binding");
    }
}
