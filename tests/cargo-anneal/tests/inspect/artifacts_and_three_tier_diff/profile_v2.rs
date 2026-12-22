// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Strict validation, rendering, and diffing of Profile v2 receipts.

use super::*;

fn profile_v2_unit(mut v2_unit: Value) -> Value {
    v2_unit["status"] = json!("selected_unit_verified");
    v2_unit["scope"] = json!({
        "kind": "selected_unit",
        "roots": ["scalar::zero"],
        "instantiations": [{ "path": "scalar::zero", "args": [] }]
    });
    v2_unit["audit"]["canonicalRoot"] = json!("Trusted.MirSemantics.UnitTheoremV2");
    v2_unit["audit"]["modelClosure"] = json!([{
        "name": "Trusted.MirSemantics.UnitTheoremV2",
        "module": "Trusted.MirSemantics"
    }]);
    v2_unit["assumptions"] = json!([
        "faithful pinned compiler capture",
        "experimental Profile v2 MIR semantics: bounded caller memory"
    ]);
    v2_unit["correspondence_provenance"] = json!({
        "applicable": false,
        "reason": "bundled Pass 2 correspondence covers Profile v1 semantics only"
    });
    v2_unit
}

#[test]
fn inspect_target_feature_profiles() {
    let tmp = tempfile::tempdir().unwrap();
    let (clean, ..) = sample_receipt_bundle(&tmp.path().join("artifacts"));
    let mut unit = profile_v2_unit(clean.clone());
    let mut previous = tmp.path().join("implicit.json");
    fs::write(&previous, serde_json::to_vec(&unit).unwrap()).unwrap();
    let mut previous_flag = "implicit";
    for (flag, features) in [
        ("baseline", "fxsr sse sse2 x87"),
        ("+avx2", "avx avx2 fxsr sse sse2 sse3 sse4.1 sse4.2 ssse3 x87"),
        ("+avx512f", "avx avx2 avx512f f16c fma fxsr sse sse2 sse3 sse4.1 sse4.2 ssse3 x87"),
    ] {
        unit["configuration"]["target_feature"] = json!(flag);
        let enabled = json!(features.split_whitespace().collect::<Vec<_>>());
        unit["configuration"]["target_features"] = enabled.clone();
        let path = tmp.path().join(format!("{flag}.json"));
        fs::write(&path, serde_json::to_vec(&unit).unwrap()).unwrap();
        let input = path.to_str().unwrap();
        let out = run_inspect(&[input, "--unknown-fields", "deny", "--format", "json"], None);
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        let parsed: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(parsed["receipt"]["target_feature"], flag);
        assert_eq!(parsed["receipt"]["target_features"], enabled);
        for format in ["ledger", "human", "markdown"] {
            let out = run_inspect(&[input, "--format", format], None);
            assert!(out.status.success());
            assert!(String::from_utf8_lossy(&out.stdout).contains(flag), "{format}");
        }
        for (strict, tier, code) in [(false, "tier_b", 0), (true, "tier_a", 1)] {
            let mut args = vec![
                "--diff",
                previous.to_str().unwrap(),
                input,
                "--format",
                "json",
                "--no-regressions",
            ];
            if strict {
                args.push("--require-unchanged-specs");
            }
            let out = run_inspect(&args, None);
            let diff: Value = serde_json::from_slice(&out.stdout).unwrap();
            assert_eq!(out.status.code(), Some(code), "{diff}");
            let changes = diff["changes"].as_array().unwrap();
            let change = changes.iter().find(|c| c["field"] == "configuration.target_feature");
            let change = change.unwrap_or_else(|| panic!("{diff}"));
            assert_eq!(change["tier"], tier);
            assert_eq!(change["base"], previous_flag);
            assert_eq!(change["head"], flag);
        }
        previous = path;
        previous_flag = flag;
    }

    let reject = |receipt: &Value, code| {
        let bytes = serde_json::to_vec(receipt).unwrap();
        let out = run_inspect(&["-", "--format", "human"], Some(&bytes));
        assert_eq!(out.status.code(), Some(code), "{out:?}");
        let report = [out.stdout, out.stderr].concat();
        let report = String::from_utf8_lossy(&report);
        assert!(report.contains("target_feature"), "{report}");
    };
    for key in ["target_feature", "target_features"] {
        let mut bad = unit.clone();
        bad["configuration"].as_object_mut().unwrap().remove(key);
        reject(&bad, 2);
        bad["configuration"][key] = Value::Null;
        reject(&bad, 2);
    }
    for (key, value) in [
        ("target", json!("aarch64-unknown-linux-gnu")),
        ("target_feature", json!("+avx")),
        ("target_feature", json!("+avx2")),
        ("target_features", json!([])),
        ("allow_foreign_exports", json!(true)),
    ] {
        let mut bad = unit.clone();
        bad["configuration"][key] = value;
        reject(&bad, 1);
    }
    let mut v1 = clean;
    v1["configuration"] = unit["configuration"].clone();
    reject(&v1, 1);
}

/// Runs the Profile v2 receipt checks.
pub(super) fn checks_profile_v2_receipts(
    tmp: &tempfile::TempDir,
    clean: Value,
    clean_path: PathBuf,
) {
    let v2_unit = profile_v2_unit(clean.clone());
    let v2_unit_path = tmp.path().join("v2_unit.json");
    fs::write(&v2_unit_path, serde_json::to_vec(&v2_unit).unwrap()).unwrap();

    let v2_json = run_inspect(
        &[
            v2_unit_path.to_str().unwrap(),
            "--require-untainted",
            "--unknown-fields",
            "deny",
            "--format",
            "json",
        ],
        None,
    );
    assert_eq!(v2_json.status.code(), Some(0), "{}", String::from_utf8_lossy(&v2_json.stderr));
    assert!(v2_json.stderr.is_empty());
    let v2_parsed: Value = serde_json::from_slice(&v2_json.stdout).unwrap();
    assert_eq!(v2_parsed["status"], "selected_unit_verified");
    assert_eq!(v2_parsed["tainted"], false);
    assert_eq!(v2_parsed["unrecognized_fields"], json!([]));
    assert_eq!(v2_parsed["invariant_violations"], json!([]));
    assert_eq!(v2_parsed["policy_violations"], json!([]));
    let receipt_str = serde_json::to_string(&v2_parsed["receipt"]).unwrap();
    assert!(receipt_str.contains("\"correspondence_applicable\":false"), "{receipt_str}");
    assert!(receipt_str.contains("Trusted.MirSemantics.UnitTheoremV2"), "{receipt_str}");

    let v2_ledger = run_inspect(&[v2_unit_path.to_str().unwrap(), "--format", "ledger"], None);
    assert_eq!(v2_ledger.status.code(), Some(0));
    assert!(
        String::from_utf8_lossy(&v2_ledger.stdout)
            .contains("audit.canonical_root=Trusted.MirSemantics.UnitTheoremV2\n")
    );
    let v2_human = run_inspect(&[v2_unit_path.to_str().unwrap(), "--format", "human"], None);
    assert_eq!(v2_human.status.code(), Some(0));
    let v2_human_out = String::from_utf8_lossy(&v2_human.stdout);
    assert!(v2_human_out.contains("Trusted.MirSemantics.UnitTheoremV2"), "{v2_human_out}");
    // Pass 2 does not certify Profile v2, so the success is qualified.
    assert!(v2_human_out.contains(" [QUALIFIED]\n"), "{v2_human_out}");
    assert!(v2_human_out.contains("correspondence=inapplicable"), "{v2_human_out}");
    assert!(v2_human_out.contains("  correspondence: inapplicable ("), "{v2_human_out}");
    let v2_md = run_inspect(&[v2_unit_path.to_str().unwrap(), "--format", "markdown"], None);
    assert_eq!(v2_md.status.code(), Some(0));
    let v2_md_out = String::from_utf8_lossy(&v2_md.stdout);
    assert!(v2_md_out.contains("selected_unit_verified"), "{v2_md_out}");
    assert!(v2_md_out.contains("`untainted`"), "{v2_md_out}");
    assert!(v2_md_out.contains("`correspondence=inapplicable`"), "{v2_md_out}");

    let v1_to_v2_diff = run_inspect(
        &[
            "--diff",
            clean_path.to_str().unwrap(),
            v2_unit_path.to_str().unwrap(),
            "--format",
            "json",
        ],
        None,
    );
    assert_eq!(v1_to_v2_diff.status.code(), Some(0));
    let diff_json: Value = serde_json::from_slice(&v1_to_v2_diff.stdout).unwrap();
    assert!(
        diff_json["changes"]
            .as_array()
            .unwrap()
            .iter()
            .any(|c| c["field"] == "audit.canonicalRoot"),
        "{diff_json}"
    );

    let mut v2_missing_assump = v2_unit.clone();
    v2_missing_assump["assumptions"] = json!(["faithful pinned compiler capture"]);
    let v2_missing_assump_path = tmp.path().join("v2_missing_assump.json");
    fs::write(&v2_missing_assump_path, serde_json::to_vec(&v2_missing_assump).unwrap()).unwrap();
    let v2_missing_out =
        run_inspect(&[v2_missing_assump_path.to_str().unwrap(), "--passive"], None);
    assert_eq!(v2_missing_out.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&v2_missing_out.stdout)
            .contains("disagrees with Profile v2 `assumptions`")
    );

    let mut v2_v1_prov = v2_unit;
    v2_v1_prov["correspondence_provenance"] = clean["correspondence_provenance"].clone();
    let v2_v1_prov_path = tmp.path().join("v2_v1_prov.json");
    fs::write(&v2_v1_prov_path, serde_json::to_vec(&v2_v1_prov).unwrap()).unwrap();
    let v2_v1_prov_out = run_inspect(&[v2_v1_prov_path.to_str().unwrap(), "--passive"], None);
    assert_eq!(v2_v1_prov_out.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&v2_v1_prov_out.stdout)
            .contains("correspondence_provenance.applicable == false")
    );
}
