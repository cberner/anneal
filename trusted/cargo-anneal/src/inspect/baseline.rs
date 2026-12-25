// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Checks of the retained artifacts of a baseline.

use std::path::Path;

use serde_json::json;

use super::{MAX_ARTIFACT_FILE_BYTES, read_artifact_under_dir};
use crate::{
    core::{
        baseline::{BASELINE_MODULE, BaselineRecord, in_baseline_namespace},
        foreign_entry::MAX_FOREIGN_ARTIFACT_JSON_DEPTH,
        inspect::strict_json::StrictJsonDom,
    },
    sha256_bytes,
};

/// Check that the receipt has a baseline exactly if the retained request, whose
/// digest the receipt records, has one. The receipt parser only compares the
/// parts of the receipt with each other, so a receipt that drops all of those
/// that mention the baseline is caught here.
pub(super) fn verify_presence(
    dir: &Path,
    baseline: Option<&BaselineRecord>,
    failures: &mut Vec<String>,
) {
    // The check of the digest reports a request that cannot be read.
    let Ok(bytes) = read_artifact_under_dir(dir, "request.json", MAX_ARTIFACT_FILE_BYTES) else {
        return;
    };
    match StrictJsonDom::parse_with_max_bytes(&bytes, MAX_ARTIFACT_FILE_BYTES as usize) {
        Ok(request) if request.get("baseline").is_some() == baseline.is_some() => {}
        Ok(_) => failures.push(
            "the receipt must have a `baseline` exactly if the retained `request.json` has one"
                .into(),
        ),
        Err(err) => {
            failures.push(format!("retained `request.json` is not valid strict JSON: {err}"));
        }
    }
}

/// Check the retained sources and the retained capture of the baseline of a
/// receipt. `audited` is the digest that `audit.sources` has for the module
/// [`BASELINE_MODULE`], which the runner generated from this capture.
pub(super) fn verify_retained(
    dir: &Path,
    baseline: &BaselineRecord,
    audited: Option<&str>,
    failures: &mut Vec<String>,
    checked_files: &mut usize,
) {
    match read_artifact_under_dir(dir, "baseline/capture/Captured.lean", MAX_ARTIFACT_FILE_BYTES) {
        Ok(bytes) => {
            *checked_files += 1;
            let module = String::from_utf8(bytes)
                .map_err(|err| err.to_string())
                .and_then(|captured| in_baseline_namespace(&captured));
            match module {
                Ok(module) if audited == Some(&sha256_bytes(module.as_bytes())) => {}
                Ok(_) => failures.push(format!(
                    "retained `baseline/capture/Captured.lean` is not the capture from which the \
                     runner made the audited module `{BASELINE_MODULE}`"
                )),
                Err(err) => failures
                    .push(format!("retained `baseline/capture/Captured.lean` is invalid: {err}")),
            }
        }
        Err(msg) => failures.push(msg),
    }
    let mut check = |rel: &str, expected: &str| {
        let bytes = match read_artifact_under_dir(dir, rel, MAX_ARTIFACT_FILE_BYTES) {
            Ok(bytes) => bytes,
            Err(msg) => {
                failures.push(msg);
                return None;
            }
        };
        *checked_files += 1;
        let actual = sha256_bytes(&bytes);
        if !actual.eq_ignore_ascii_case(expected) {
            failures.push(format!(
                "artifact `{rel}` SHA-256 mismatch: expected {expected}, got {actual}"
            ));
        }
        Some(bytes)
    };
    for source in &baseline.sources {
        check(&format!("baseline/rust/{}", source.relative_path), &source.sha256);
    }
    let Some(capture) = check("baseline/capture/capture.json", &baseline.capture_sha256) else {
        return;
    };
    // The capture of the other program has the same limits.
    match StrictJsonDom::parse_with_limits(
        &capture,
        MAX_ARTIFACT_FILE_BYTES as usize,
        MAX_FOREIGN_ARTIFACT_JSON_DEPTH,
    ) {
        Ok(capture) => {
            // The receipt copies these from the capture.
            for (key, recorded) in [
                ("configuration", json!(baseline.configuration)),
                ("selected", json!(baseline.selected)),
            ] {
                if capture.get(key) != Some(&recorded) {
                    failures.push(format!(
                        "retained `baseline/capture/capture.json` `{key}` disagrees with the \
                         `baseline` of the receipt"
                    ));
                }
            }
        }
        Err(err) => failures.push(format!(
            "retained `baseline/capture/capture.json` is not valid strict JSON: {err}"
        )),
    }
}

#[cfg(test)]
mod tests {
    use std::fs;

    use serde_json::Value;

    use super::*;
    use crate::core::baseline::{BaselineBody, BaselineSource};

    #[test]
    fn binds_the_retained_baseline_to_the_receipt() {
        let dir = tempfile::tempdir().unwrap();
        fs::create_dir_all(dir.path().join("baseline/rust/src")).unwrap();
        fs::create_dir_all(dir.path().join("baseline/capture")).unwrap();
        let source = b"pub fn f() {}\n";
        let selected = json!([{"def_id": 1, "path": "f", "body_index": 0}]);
        let capture = json!({"configuration": {"crate_name": "demo"}, "selected": selected});
        let write_capture = |capture: &Value| {
            let bytes = serde_json::to_vec(capture).unwrap();
            fs::write(dir.path().join("baseline/capture/capture.json"), &bytes).unwrap();
            sha256_bytes(&bytes)
        };
        fs::write(dir.path().join("baseline/rust/src/lib.rs"), source).unwrap();
        let module = "\nnamespace Captured\ndef program := body_0\nend Captured\n";
        let retained = dir.path().join("baseline/capture/Captured.lean");
        fs::write(&retained, module).unwrap();
        let audited = sha256_bytes(in_baseline_namespace(module).unwrap().as_bytes());
        let record = BaselineRecord {
            capture_sha256: write_capture(&capture),
            sources: vec![BaselineSource {
                relative_path: "src/lib.rs".into(),
                sha256: sha256_bytes(source),
            }],
            configuration: capture["configuration"].as_object().unwrap().clone(),
            selected: vec![BaselineBody { def_id: 1, path: "f".into(), body_index: 0 }],
        };
        let failures = |record: &BaselineRecord| {
            let (mut failures, mut checked) = (Vec::new(), 0);
            verify_retained(dir.path(), record, Some(&audited), &mut failures, &mut checked);
            (failures, checked)
        };
        assert_eq!(failures(&record), (vec![], 3));

        // The runner accepts a capture report with up to 128 levels.
        let mut deep = capture.clone();
        deep["program"] = (0..100).fold(json!(0), |inner, _| json!([inner]));
        let deep = BaselineRecord { capture_sha256: write_capture(&deep), ..record.clone() };
        assert_eq!(failures(&deep), (vec![], 3));
        write_capture(&capture);

        // The request says whether the run had a baseline.
        let presence = |request: &Value, baseline: Option<&BaselineRecord>| {
            fs::write(dir.path().join("request.json"), request.to_string()).unwrap();
            let mut failures = Vec::new();
            verify_presence(dir.path(), baseline, &mut failures);
            failures
        };
        let with = json!({"baseline": {"compilation": {}}});
        assert!(presence(&with, Some(&record)).is_empty());
        assert!(presence(&json!({}), None).is_empty());
        for failures in [presence(&with, None), presence(&json!({}), Some(&record))] {
            assert!(failures[0].contains("must have a `baseline` exactly if"), "{failures:?}");
        }

        // The audited module must come from the retained capture.
        for (text, expected) in [
            (module.replace("body_0", "body_1"), "is not the capture from which"),
            (module.replace("end Captured", "end"), "is invalid"),
        ] {
            fs::write(&retained, text).unwrap();
            let (failures, _) = failures(&record);
            assert!(failures.len() == 1 && failures[0].contains(expected), "{failures:?}");
        }
        fs::write(&retained, module).unwrap();

        let mut other = record.clone();
        other.configuration.insert("crate_name".into(), json!("other"));
        assert!(failures(&other).0[0].contains("`configuration` disagrees"));
        let mut other = record.clone();
        other.sources[0].sha256 = "0".repeat(64);
        assert!(failures(&other).0[0].contains("`baseline/rust/src/lib.rs` SHA-256 mismatch"));
        write_capture(&json!({"configuration": {"crate_name": "demo"}, "selected": []}));
        let (changed, _) = failures(&record);
        assert!(changed[0].contains("`baseline/capture/capture.json` SHA-256 mismatch"));
        assert!(changed[1].contains("`selected` disagrees"), "{changed:?}");
        fs::remove_dir_all(dir.path().join("baseline")).unwrap();
        assert_eq!(failures(&record).0.len(), 3);
    }
}
