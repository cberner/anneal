// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The baseline of a run: the program of another revision of a package. The
//! specification takes it as its argument, so that it can compare functions of
//! both revisions (`Trusted.MirSemantics.ReplacesV2`).

use std::{collections::BTreeSet, fmt};

use serde::{Deserialize, Serialize};
use serde_json::{Map, Value};

/// The module of the captured baseline. Authored modules cannot use the
/// namespace `Captured`.
pub const BASELINE_MODULE: &str = "Captured.Baseline";

/// The program in [`BASELINE_MODULE`], to which the claim applies the
/// specification.
pub const BASELINE_PROGRAM: &str = "Captured.Baseline.program";

/// The entry of a capture report, and its value, that say that the report is
/// about the baseline.
pub const BASELINE_REPORT: (&str, &str) = ("program", "baseline");

/// How an error about the baseline starts if it is not a capture report.
pub const BASELINE_ERROR: &str = "cannot capture the baseline: ";

/// The entry of `assumptions` in every receipt with a baseline.
/// `Trusted.MirSemantics.ReplacesV2` requires the same types in both
/// signatures, but the model does not record the names of fields and variants.
pub const BASELINE_TYPES_ASSUMPTION: &str = "a comparison with the baseline matches the types in \
     both signatures by path hash, layout and field types, but not by the names of fields and \
     variants; if a revision renames or reorders them, equal values can have another meaning, so \
     review each change of these types";

/// The entries of a capture `configuration` that both programs of a run share.
/// The runner passes the same options to both captures.
const SHARED_CONFIGURATION: [&str; 12] = [
    "allow_foreign_exports",
    "allowed_unstable_features",
    "debug_assertions",
    "endian",
    "externs",
    "mir_preserve_ub",
    "opt_level",
    "overflow_checks",
    "panic",
    "pointer_bits",
    "target",
    "target_feature",
];

/// The other entries that the `configuration` of a baseline can have.
const OWN_CONFIGURATION: [&str; 10] = [
    "cfg",
    "crate_name",
    "crate_root",
    "crate_type",
    "declared_source_files",
    "edition",
    "env",
    "incomplete_observed_unstable_features",
    "observed_unstable_features",
    "stabilized_features_present",
];

/// Reject a baseline whose `configuration` has any other entry. Capture adds an
/// entry for each relaxation, and the result has to say what the relaxation
/// means for the baseline.
pub fn check_configuration_entries(configuration: &Map<String, Value>) -> Result<(), String> {
    let known = |key: &str| SHARED_CONFIGURATION.contains(&key) || OWN_CONFIGURATION.contains(&key);
    match configuration.keys().find(|key| !known(key)) {
        Some(key) => Err(format!("a baseline does not support `configuration.{key}`")),
        None => Ok(()),
    }
}

/// The number of source files of the baseline, whether they are the same as
/// those of the captured program, and with which other settings it was built.
/// The arguments have the `sources` and the `configuration` of the two
/// captures. The settings are those of `OWN_CONFIGURATION` that can change what
/// a function does.
pub fn describe_sources(baseline: &Value, captured: &Value) -> String {
    let files = baseline["sources"].as_array().map_or(0, Vec::len);
    let mut text = format!("{files} source file(s)");
    if baseline["sources"] == captured["sources"] {
        text.push_str(" without a change");
    }
    let [old, new] = [baseline, captured].map(|program| &program["configuration"]);
    let other: Vec<&str> = ["cfg", "crate_type", "edition", "env"]
        .into_iter()
        .filter(|key| old.get(key) != new.get(key))
        .collect();
    if !other.is_empty() {
        text.push_str(&format!(", built with other {}", other.join(", ")));
    }
    text
}

/// Move the module that capture generated for a baseline from the namespace
/// `Captured` to [`BASELINE_MODULE`]. Capture opens and closes the namespace
/// once, each on a line of its own, and escapes line breaks in literals.
pub fn in_baseline_namespace(captured: &str) -> Result<String, String> {
    let mut source = captured.to_owned();
    for keyword in ["namespace", "end"] {
        let line = format!("\n{keyword} Captured\n");
        if source.matches(&line).count() != 1 {
            return Err(format!("the baseline capture must have one line `{keyword} Captured`"));
        }
        source = source.replacen(&line, &format!("\n{keyword} {BASELINE_MODULE}\n"), 1);
    }
    Ok(source)
}

/// One source file of the baseline.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct BaselineSource {
    pub relative_path: String,
    pub sha256: String,
}

/// One selected body of the baseline.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct BaselineBody {
    pub def_id: u64,
    pub path: String,
    pub body_index: u64,
}

/// The `baseline` of a receipt: what identifies the other revision.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct BaselineRecord {
    pub capture_sha256: String,
    pub sources: Vec<BaselineSource>,
    /// The `configuration` of the capture.
    pub configuration: Map<String, Value>,
    pub selected: Vec<BaselineBody>,
}

impl BaselineRecord {
    /// Check the digests, the paths of the sources, and the configuration,
    /// where `captured` is the configuration of the captured program.
    pub fn validate(&self, captured: &Map<String, Value>) -> Result<(), String> {
        if !super::is_sha256_hex(&self.capture_sha256) {
            return Err("`capture_sha256` is not a SHA-256 digest".into());
        }
        check_configuration_entries(&self.configuration)?;
        let files: BTreeSet<&str> =
            self.sources.iter().map(|source| source.relative_path.as_str()).collect();
        let declared: Option<BTreeSet<&str>> = self
            .configuration
            .get("declared_source_files")
            .and_then(Value::as_array)
            .and_then(|files| files.iter().map(Value::as_str).collect());
        if files.is_empty() || files.len() != self.sources.len() || declared != Some(files) {
            return Err("`sources` must list each of `configuration.declared_source_files`".into());
        }
        for source in &self.sources {
            if !super::is_clean_relative_path(&source.relative_path) {
                return Err(format!("source path `{}` is not clean", source.relative_path));
            }
            if !super::is_sha256_hex(&source.sha256) {
                return Err(format!("source `{}` has no SHA-256 digest", source.relative_path));
            }
        }
        for key in SHARED_CONFIGURATION {
            if self.configuration.get(key) != captured.get(key) {
                return Err(format!("`configuration.{key}` differs from the captured program"));
            }
        }
        for key in ["crate_name", "crate_root", "crate_type", "edition"] {
            if self.configuration.get(key).and_then(Value::as_str).is_none_or(str::is_empty) {
                return Err(format!("`configuration.{key}` must be a non-empty string"));
            }
        }
        Ok(())
    }

    /// The list `key` of the configuration, which capture leaves out if it is
    /// empty.
    pub fn configured_list(&self, key: &str) -> Result<Vec<String>, String> {
        let Some(value) = self.configuration.get(key) else {
            return Ok(Vec::new());
        };
        let names: Option<Vec<String>> = value
            .as_array()
            .and_then(|names| names.iter().map(|name| name.as_str().map(str::to_owned)).collect());
        names
            .filter(|names| !names.is_empty() && names.windows(2).all(|pair| pair[0] < pair[1]))
            .ok_or_else(|| {
                format!("`configuration.{key}` must be a non-empty, strictly sorted list of names")
            })
    }

    /// The name of the crate that was captured.
    pub fn crate_name(&self) -> &str {
        self.configuration.get("crate_name").and_then(Value::as_str).unwrap_or("<unknown>")
    }
}

impl fmt::Display for BaselineRecord {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let files = self.sources.len();
        write!(f, "{} ({files} file(s), capture {})", self.crate_name(), self.capture_sha256)
    }
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;

    fn configuration(edit: impl FnOnce(&mut Value)) -> Map<String, Value> {
        let mut configuration = json!({
            "crate_name": "demo",
            "crate_root": "src/lib.rs",
            "crate_type": "lib",
            "declared_source_files": ["src/lib.rs"],
            "edition": "2024",
            "panic": "unwind",
        });
        edit(&mut configuration);
        configuration.as_object().unwrap().clone()
    }

    fn record() -> BaselineRecord {
        BaselineRecord {
            capture_sha256: "0".repeat(64),
            sources: vec![BaselineSource {
                relative_path: "src/lib.rs".to_owned(),
                sha256: "0".repeat(64),
            }],
            configuration: configuration(|_| {}),
            selected: vec![],
        }
    }

    #[test]
    fn records_need_digests_and_clean_source_paths() {
        let captured = configuration(|_| {});
        let ok = record();
        assert_eq!(ok.validate(&captured), Ok(()));
        assert_eq!(ok.to_string(), format!("demo (1 file(s), capture {})", ok.capture_sha256));
        let edits: [(fn(&mut BaselineRecord), &str); 7] = [
            (|r| r.capture_sha256 = "1".to_owned(), "`capture_sha256` is not"),
            (|r| r.sources[0].sha256 = "1".to_owned(), "has no SHA-256 digest"),
            (
                |r| {
                    r.sources[0].relative_path = "../lib.rs".to_owned();
                    r.configuration["declared_source_files"] = json!(["../lib.rs"]);
                },
                "is not clean",
            ),
            (|r| r.sources.clear(), "`sources` must list each"),
            (|r| r.sources.push(r.sources[0].clone()), "`sources` must list each"),
            (
                |r| r.configuration["declared_source_files"] = json!(["src/lib.rs", "src/a.rs"]),
                "`sources` must list each",
            ),
            (
                |r| {
                    r.sources.clear();
                    r.configuration["declared_source_files"] = json!([]);
                },
                "`sources` must list each",
            ),
        ];
        for (edit, expected) in edits {
            let mut bad = record();
            edit(&mut bad);
            let error = bad.validate(&captured).unwrap_err();
            assert!(error.contains(expected), "{expected}: {error}");
        }
    }

    #[test]
    fn both_programs_have_the_same_build_options() {
        let mut record = record();
        let captured = configuration(|c| c["crate_name"] = json!("new_demo"));
        assert_eq!(record.validate(&captured), Ok(()));
        for key in [
            "allow_foreign_exports",
            "allowed_unstable_features",
            "debug_assertions",
            "endian",
            "externs",
            "mir_preserve_ub",
            "opt_level",
            "overflow_checks",
            "panic",
            "pointer_bits",
            "target",
            "target_feature",
        ] {
            let captured = configuration(|c| c[key] = json!("other"));
            let error = record.validate(&captured).unwrap_err();
            assert!(error.contains(&format!("`configuration.{key}` differs")), "{error}");
        }
        for key in ["crate_name", "crate_root", "crate_type", "edition"] {
            record.configuration = configuration(|c| c[key] = json!(42));
            let error = record.validate(&captured).unwrap_err();
            assert!(error.contains(&format!("`configuration.{key}` must be")), "{error}");
        }
    }

    #[test]
    fn names_what_differs_in_a_baseline() {
        let capture = |digit: &str, edit: fn(&mut Value)| {
            json!({
                "sources": [{"relative_path": "src/lib.rs", "sha256": digit.repeat(64)}],
                "configuration": configuration(edit),
            })
        };
        let captured = capture("1", |_| {});
        let describe = |digit, edit| describe_sources(&capture(digit, edit), &captured);
        assert_eq!(describe("0", |c| c["crate_name"] = json!("old_demo")), "1 source file(s)");
        assert_eq!(describe("1", |_| {}), "1 source file(s) without a change");
        assert_eq!(
            describe("1", |c| c["edition"] = json!("2021")),
            "1 source file(s) without a change, built with other edition"
        );
        assert_eq!(
            describe("0", |c| {
                c["cfg"] = json!(["feature=\"std\""]);
                c["crate_type"] = json!("bin");
                c["env"] = json!({"A": "1"});
            }),
            "1 source file(s), built with other cfg, crate_type, env"
        );
    }

    #[test]
    fn moves_the_captured_module_to_its_own_namespace() {
        let module = "module\nprelude\n\nnamespace Captured\n\ndef program := body_0\n\n\
                      end Captured\n\nend\n";
        let moved = in_baseline_namespace(module).unwrap();
        assert_eq!(
            moved,
            "module\nprelude\n\nnamespace Captured.Baseline\n\ndef program := body_0\n\n\
             end Captured.Baseline\n\nend\n"
        );
        for bad in [
            moved.as_str(),
            "\nnamespace Captured\n",
            "\nend Captured\n",
            "\nnamespace Captured\n\nnamespace Captured\n\nend Captured\n",
        ] {
            assert!(in_baseline_namespace(bad).is_err(), "{bad:?}");
        }
    }

    /// These entries stand for assumptions that nothing states for a baseline.
    #[test]
    fn baselines_support_no_other_configuration_entry() {
        let mut record = record();
        for key in [
            "assumed_stubs",
            "concurrent",
            "experimental_tree_borrows",
            "modeled_library_types",
            "pruned_native_libraries",
            "stdlib_crate",
            "unknown",
        ] {
            record.configuration = configuration(|c| c[key] = json!(true));
            let error = record.validate(&record.configuration).unwrap_err();
            assert!(error.contains(&format!("not support `configuration.{key}`")), "{error}");
        }
    }

    #[test]
    fn lists_are_sorted_and_not_empty() {
        let mut record = record();
        assert_eq!(record.configured_list("observed_unstable_features"), Ok(vec![]));
        record.configuration =
            configuration(|c| c["observed_unstable_features"] = json!(["a", "b"]));
        assert_eq!(
            record.configured_list("observed_unstable_features"),
            Ok(vec!["a".into(), "b".into()])
        );
        for bad in [json!("a"), json!([]), json!([1]), json!(["b", "a"]), json!(["a", "a"])] {
            record.configuration = configuration(|c| c["observed_unstable_features"] = bad.clone());
            assert!(record.configured_list("observed_unstable_features").is_err(), "{bad}");
        }
    }
}
