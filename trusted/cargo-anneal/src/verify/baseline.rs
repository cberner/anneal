// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The baseline of `cargo anneal verify`: the program of another revision of
//! the package, which the specification compares with the captured program.
//!
//! The runner captures both revisions with the same selection, target, CPU
//! features, panic strategy, overflow checks and pinned libraries, and passes
//! the program of the baseline to the specification. Each revision keeps its
//! own `cfg`, `env`, edition and crate type. The runner writes nothing to
//! either source tree.

use std::{
    fs,
    path::{Path, PathBuf},
};

use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use super::{
    CaptureOutcome, CaptureReceipt, CapturedBodyMeta, CapturedUnstableFeatures, Compilation, Error,
    Request, Result, Scope, SelectedTools, SourceIdentity, SymlinkPolicy, VerifyArgs,
    cargo_compilation, cargo_target_paths, error, io, run_capture_process,
    stage_request_rust_inputs, validate_env_binding, validate_excluded_census, write,
};
use crate::{
    TargetModule, TargetRole,
    core::baseline::{
        BASELINE_ERROR, BASELINE_MODULE, BASELINE_PROGRAM, BASELINE_REPORT,
        BASELINE_TYPES_ASSUMPTION, BaselineRecord, check_configuration_entries,
        in_baseline_namespace,
    },
    sha256_bytes,
    shard::ShardConfig,
};

/// The other revision that a request compares with. Its scope is that of the
/// request.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Baseline {
    pub(super) compilation: Compilation,
}

/// Private copies of the sources of the baseline.
pub(super) struct StagedBaseline {
    source_root: PathBuf,
    sources: Vec<SourceIdentity>,
    /// The directory of the run.
    work: PathBuf,
}

/// The captured program of the baseline.
pub(super) struct CapturedBaseline {
    pub(super) module: TargetModule,
    pub(super) capture_ms: u128,
    outcome: CaptureOutcome,
    sources: Vec<SourceIdentity>,
}

impl Baseline {
    /// The package at `manifest`, built with the options in `args`.
    pub(super) fn from_manifest(
        args: &VerifyArgs,
        manifest: &Path,
        skip_dir: Option<&Path>,
    ) -> Result<Self> {
        let (compilation, _, _) = cargo_compilation(
            manifest,
            args.target.as_deref(),
            args.panic,
            args.overflow_checks,
            args.experimental_tree_borrows,
            args.concurrent,
            args.target_feature,
            &args.select,
            &args.instantiate,
            &args.exclude_trait,
            &args.assume_stub,
            &args.features,
            args.all_features,
            args.no_default_features,
            skip_dir,
        )
        .map_err(about_baseline)?;
        Ok(Self { compilation })
    }

    /// Reject a request that cannot compare two programs. `ReplacesV2` does not
    /// hold for two builds that differ in one of these options
    /// (`Trusted.MirSemantics.SameBuildV2`), so this only reports it early. The
    /// exception is `externs`: a receipt has one list of pinned libraries,
    /// which is about both programs.
    pub(super) fn check(&self, request: &Request) -> Result<()> {
        let unsupported = |detail: String| Err(error("unsupported", "request", detail));
        let (old, new) = (&self.compilation, &request.compilation);
        for (compilation, side) in [(old, "the baseline"), (new, "a request with a baseline")] {
            if compilation.experimental_tree_borrows
                || compilation.concurrent
                || compilation.stdlib_crate.is_some()
            {
                return unsupported(format!(
                    "{side} supports neither experimental_tree_borrows, concurrent, nor \
                     stdlib_crate"
                ));
            }
        }
        if request.proof.spec_closure.is_some() {
            return unsupported("a request with a baseline supports no proof.spec_closure".into());
        }
        // `ReplacesV2` never holds for a function that can reach a stub.
        if !request.scope.assumed_stubs().is_empty() {
            return unsupported("a request with a baseline supports no assumed stubs".into());
        }
        for (option, same) in [
            ("target", old.target == new.target),
            ("target_feature", old.target_feature == new.target_feature),
            ("externs", old.externs == new.externs),
            ("panic", old.panic == new.panic),
            ("overflow_checks", old.overflow_checks == new.overflow_checks),
        ] {
            if !same {
                return unsupported(format!(
                    "the baseline must be built with the same `{option}` as the request"
                ));
            }
        }
        for (key, value) in &old.env {
            validate_env_binding(key, value).map_err(|msg| error("unsupported", "request", msg))?;
        }
        Ok(())
    }

    /// Copy the sources of the baseline into `work`.
    pub(super) fn stage(
        &self,
        base: &Path,
        work: &Path,
        symlink_policy: SymlinkPolicy,
        originals: &mut Vec<(PathBuf, String)>,
    ) -> Result<StagedBaseline> {
        let (source_root, sources) = stage_request_rust_inputs(
            &self.compilation,
            base,
            &work.join("baseline").join("rust"),
            symlink_policy,
            originals,
        )
        .map_err(about_baseline)?;
        Ok(StagedBaseline { source_root, sources, work: work.to_path_buf() })
    }
}

impl StagedBaseline {
    /// Capture the baseline of `request` with the pinned libraries
    /// `extern_inputs`.
    pub(super) fn capture(
        self,
        tools: &SelectedTools,
        request: &Request,
        baseline: &Baseline,
        extern_inputs: &[(String, PathBuf)],
        allowed_unstable_features: &[&str],
        write_compiler_stderr: impl FnMut(&[u8]),
    ) -> Result<CapturedBaseline> {
        let dir = self.work.join("baseline");
        let capture_dir = dir.join("capture");
        // One file holds the whole program, whatever its size.
        let unsharded = ShardConfig {
            shard_min_bodies: usize::MAX,
            shard_max_bodies: usize::MAX,
            shard_max_ast_nodes: usize::MAX,
        };
        let outcome = run_capture_process(
            tools,
            // MIR observations are about the crate that the run captures.
            &[],
            &baseline.compilation,
            &request.scope,
            extern_inputs,
            &self.sources,
            &dir.join("rust"),
            &self.source_root,
            &capture_dir,
            &dir,
            unsharded,
            None,
            allowed_unstable_features,
            write_compiler_stderr,
        )
        .map_err(about_baseline)?;
        if outcome.shards.is_some() || outcome.ffi_exports.is_some() {
            return Err(error(
                "unsupported",
                "capture",
                "a baseline supports neither capture shards nor foreign-ABI exports",
            ));
        }
        check_manifest(&outcome.manifest, &request.scope)?;
        let captured =
            fs::read_to_string(capture_dir.join("Captured.lean")).map_err(|e| io("capture", e))?;
        let source = in_baseline_namespace(&captured)
            .map_err(|detail| error("tool_failed", "capture", detail))?;
        // The other captured modules have the same place.
        let path = self.work.join("capture").join("Captured").join("Baseline.lean");
        write(&path, source.as_bytes())?;
        Ok(CapturedBaseline {
            module: TargetModule {
                module: BASELINE_MODULE.to_owned(),
                expected_sha256: sha256_bytes(source.as_bytes()),
                source: path,
                role: TargetRole::Capture,
            },
            capture_ms: outcome.capture_ms,
            outcome,
            sources: self.sources,
        })
    }
}

impl CapturedBaseline {
    /// Check that the same capture tool captured both programs, and that both
    /// have the profile for which `ReplacesV2` is defined.
    pub(super) fn check_captured(
        &self,
        capture_binary_sha256: &str,
        mir_profile_version: u32,
    ) -> Result<()> {
        if self.outcome.capture_binary_sha256 != capture_binary_sha256 {
            return Err(error(
                "tool_failed",
                "binding",
                "capture executable changed during verification",
            ));
        }
        check_profile_version(mir_profile_version, "the program of a request with a baseline")
    }

    pub(super) fn unstable_features(&self) -> &CapturedUnstableFeatures {
        &self.outcome.unstable_features
    }

    pub(super) fn has_panic_handler(&self) -> bool {
        self.outcome.manifest.program.has_local_panic_handler
    }

    /// What the result assumes about the baseline, in addition to the
    /// assumptions about both programs.
    pub(super) fn assumptions(&self) -> Vec<String> {
        assumptions(&self.outcome.manifest)
    }

    /// The `baseline` of the receipt, a [`BaselineRecord`]. `captured` is the
    /// `configuration` of the captured program.
    pub(super) fn receipt(&self, captured: &Value) -> Result<Value> {
        let record = json!({
            "capture_sha256": self.outcome.capture_sha256,
            "sources": self.sources,
            "configuration": self.outcome.manifest.configuration,
            "selected": self.outcome.manifest.selected,
        });
        validate_record(&record, captured)?;
        Ok(record)
    }
}

/// [`cargo_target_paths`] for the manifest of the baseline.
pub(super) fn target_paths(manifest: &Path) -> Result<Vec<PathBuf>> {
    cargo_target_paths(manifest).map_err(about_baseline)
}

/// The import of the baseline and the specification of the claim. A run with a
/// baseline applies the specification to its program.
pub(super) fn claim_parts(specification: &str, has_baseline: bool) -> (String, String) {
    if has_baseline {
        (
            format!("import {BASELINE_MODULE}\n"),
            format!("(_root_.{specification} _root_.{BASELINE_PROGRAM})"),
        )
    } else {
        (String::new(), format!("_root_.{specification}"))
    }
}

/// Say that `error` is about the baseline. The report of the capture tool stays
/// JSON, from which `output` and `diagnostics` list what capture refuses.
fn about_baseline(mut error: Error) -> Error {
    error.detail = match serde_json::from_str::<Value>(&error.detail) {
        Ok(Value::Object(mut report)) => {
            let (key, value) = BASELINE_REPORT;
            report.insert(key.to_owned(), json!(value));
            Value::Object(report).to_string()
        }
        _ => format!("{BASELINE_ERROR}{}", error.detail),
    };
    error
}

/// Check that a run can compare with the captured program of `manifest`, and
/// that the receipt can describe it.
fn check_manifest(manifest: &CaptureReceipt, scope: &Scope) -> Result<()> {
    manifest
        .configuration
        .as_object()
        .ok_or_else(|| "the baseline has no `configuration`".to_owned())
        .and_then(check_configuration_entries)
        .map_err(|detail| error("unsupported", "capture", detail))?;
    check_profile_version(manifest.program.mir_profile_version, "the baseline")?;
    validate_excluded_census(&manifest.census, scope).map(|_| ())
}

/// Check the `baseline` of a receipt as `cargo anneal inspect` does, which
/// rejects a receipt with an invalid one.
fn validate_record(record: &Value, captured: &Value) -> Result<()> {
    BaselineRecord::deserialize(record)
        .map_err(|e| e.to_string())
        .and_then(|record| {
            let captured = captured.as_object().ok_or("the captured program has no configuration")?;
            record.validate(captured)
        })
        .map_err(|detail| {
            error("tool_failed", "receipt", format!("`baseline` invalid: {detail}"))
        })
}

fn assumptions(manifest: &CaptureReceipt) -> Vec<String> {
    let hardware = manifest.program.bodies.iter().filter_map(CapturedBodyMeta::hardware_assumption);
    std::iter::once(BASELINE_TYPES_ASSUMPTION.to_owned())
        .chain(hardware.map(|assumption| format!("in the baseline, {assumption}")))
        .collect()
}

fn check_profile_version(version: u32, program: &str) -> Result<()> {
    if version != 2 {
        return Err(error(
            "unsupported",
            "capture",
            format!(
                "{program} must have MIR Profile v2, but it has version {version} (capture uses \
                 version 1 if no captured function needs more than scalars)"
            ),
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::ffi::OsStr;

    use super::{
        super::{
            checkout_input_dirs, overwrite_protected_inputs, tests::parse_verify_args,
            validate_receipt_out_pre_stage,
        },
        *,
    };
    use crate::diagnostics::hint_for_failure;

    fn request(edit: impl FnOnce(&mut Value)) -> Request {
        let compilation = |root: &str| {
            json!({
                "source_root": root,
                "crate_root": "lib.rs",
                "crate_name": "demo",
                "source_files": ["lib.rs"],
            })
        };
        let mut request = json!({
            "schema_version": 1,
            "compilation": compilation("new"),
            "baseline": {"compilation": compilation("old")},
            "scope": {"kind": "selected_unit", "roots": ["f"]},
            "proof": {"source_root": "proof", "sources": []},
        });
        edit(&mut request);
        serde_json::from_value(request).unwrap()
    }

    #[test]
    fn baselines_need_the_same_build_options() {
        fn pins() -> Value {
            json!({"dep": {"path": "externs/libdep.rlib", "sha256": "0".repeat(64)}})
        }
        let check = |edit: fn(&mut Value)| {
            let request = request(edit);
            request.baseline.as_ref().unwrap().check(&request).map_err(|e| e.detail)
        };
        assert_eq!(check(|_| {}), Ok(()));
        assert_eq!(
            check(|r| {
                r["compilation"]["externs"] = pins();
                r["baseline"]["compilation"]["externs"] = pins();
            }),
            Ok(())
        );
        // The package may change in any other way.
        assert_eq!(
            check(|r| {
                r["baseline"]["compilation"]["crate_name"] = json!("old_demo");
                r["baseline"]["compilation"]["edition"] = json!("2021");
                r["baseline"]["compilation"]["cfg"] = json!(["feature=\"std\""]);
            }),
            Ok(())
        );
        let edits: [(fn(&mut Value), &str); 12] = [
            (|r| r["baseline"]["compilation"]["panic"] = json!("abort"), "`panic`"),
            (|r| r["compilation"]["overflow_checks"] = json!(true), "`overflow_checks`"),
            (|r| r["compilation"]["target_feature"] = json!("avx2"), "`target_feature`"),
            (|r| r["compilation"]["target"] = json!("aarch64-unknown-linux-gnu"), "`target`"),
            (|r| r["compilation"]["concurrent"] = json!(true), "a request with a baseline"),
            (|r| r["baseline"]["compilation"]["concurrent"] = json!(true), "the baseline supports"),
            (|r| r["compilation"]["stdlib_crate"] = json!("core"), "stdlib_crate"),
            (|r| r["compilation"]["externs"] = pins(), "`externs`"),
            (|r| r["baseline"]["compilation"]["externs"] = pins(), "`externs`"),
            (|r| r["proof"]["spec_closure"] = json!("golden.json"), "proof.spec_closure"),
            (|r| r["scope"]["assumed_stubs"] = json!(["g"]), "no assumed stubs"),
            (|r| r["baseline"]["compilation"]["env"] = json!({"A=B": "1"}), "A=B"),
        ];
        for (edit, detail) in edits {
            let error = check(edit).unwrap_err();
            assert!(error.contains(detail), "{detail}: {error}");
        }
    }

    /// The report about a captured baseline.
    fn manifest(edit: impl FnOnce(&mut Value)) -> CaptureReceipt {
        let mut manifest = json!({
            "configuration": {"crate_name": "demo", "panic": "abort"},
            "source_files": [],
            "census": [],
            "selected": [],
            "program": {
                "scope": {"kind": "selected_unit", "roots": ["f"]},
                "target_feature": null,
                "mir_profile_version": 2,
                "bodies": [{
                    "arg_count": 1,
                    "identity": "rust-path-v1::f",
                    "is_unsafe": false,
                }],
            },
        });
        edit(&mut manifest);
        serde_json::from_value(manifest).unwrap()
    }

    #[test]
    fn refuses_a_baseline_that_a_receipt_cannot_describe() {
        let scope = request(|_| {}).scope;
        let check = |edit: fn(&mut Value)| check_manifest(&manifest(edit), &scope);
        assert!(check(|_| {}).is_ok());
        let edits: [(fn(&mut Value), &str); 4] = [
            (
                |m| m["configuration"]["assumed_stubs"] = json!(["g"]),
                "a baseline does not support `configuration.assumed_stubs`",
            ),
            (
                |m| m["configuration"]["new_relaxation"] = json!(true),
                "a baseline does not support `configuration.new_relaxation`",
            ),
            (|m| m["configuration"] = json!([]), "has no `configuration`"),
            (|m| m["program"]["mir_profile_version"] = json!(1), "version 1"),
        ];
        for (edit, detail) in edits {
            let error = check(edit).unwrap_err();
            assert_eq!(error.status, "unsupported", "{}", error.detail);
            assert!(error.detail.contains(detail), "{detail}: {}", error.detail);
        }
    }

    #[test]
    fn states_what_the_result_assumes_about_the_baseline() {
        let types = "a comparison with the baseline matches the types in both signatures by path \
                     hash, layout and field types, but not by the names of fields and variants; if \
                     a revision renames or reorders them, equal values can have another meaning, \
                     so review each change of these types";
        assert_eq!(assumptions(&manifest(|_| {})), [types]);
        assert_eq!(
            assumptions(&manifest(|m| {
                m["program"]["bodies"][0]["target_feature"] = json!(["avx2"]);
            })),
            [
                types,
                "in the baseline, entry to rust-path-v1::f requires CPU support for avx2 and its \
                 implied features"
            ]
        );

        let features = |observed: &[&str], incomplete: &[&str]| CapturedUnstableFeatures {
            observed: observed.iter().map(|name| (*name).to_owned()).collect(),
            incomplete_observed: incomplete.iter().map(|name| (*name).to_owned()).collect(),
        };
        let mut both = features(&["b"], &[]);
        both.extend(&features(&["a", "b"], &["a"]));
        assert_eq!(both, features(&["a", "b"], &["a"]));
    }

    /// The result never contains a record of the baseline that `cargo anneal
    /// inspect` rejects.
    #[test]
    fn rejects_an_invalid_record_of_the_baseline() {
        let configuration = json!({
            "crate_name": "demo",
            "crate_root": "lib.rs",
            "crate_type": "lib",
            "edition": "2024",
            "declared_source_files": ["lib.rs"],
            "target": "x86_64-unknown-linux-gnu",
            "panic": "unwind",
        });
        let check = |edit: fn(&mut Value)| {
            let mut record = json!({
                "capture_sha256": "1".repeat(64),
                "sources": [{"relative_path": "lib.rs", "sha256": "2".repeat(64)}],
                "configuration": configuration,
                "selected": [],
            });
            edit(&mut record);
            validate_record(&record, &configuration)
        };
        assert!(check(|_| {}).is_ok());
        let edits: [(fn(&mut Value), &str); 3] = [
            (|r| r["configuration"]["panic"] = json!("abort"), "`configuration.panic` differs"),
            (|r| r["sources"] = json!([]), "`sources` must list each"),
            (|r| r["new_field"] = json!(1), "unknown field `new_field`"),
        ];
        for (edit, detail) in edits {
            let error = check(edit).unwrap_err();
            assert_eq!((error.status, error.phase), ("tool_failed", "receipt"));
            assert!(error.detail.contains(detail), "{detail}: {}", error.detail);
        }
    }

    #[test]
    fn outputs_cannot_replace_files_of_the_baseline() {
        let temporary = tempfile::tempdir().unwrap();
        let dir = fs::canonicalize(temporary.path()).unwrap();
        for file in ["old/lib.rs", "old/table", "old/Cargo.toml", "new/lib.rs", "new/Cargo.toml"] {
            fs::create_dir_all(dir.join(file).parent().unwrap()).unwrap();
            fs::write(dir.join(file), "").unwrap();
        }
        let protects = |options: &[&OsStr], label: &str, file: &Path| {
            let args = parse_verify_args(options);
            let dirs = checkout_input_dirs(&args);
            assert!(dirs.contains(&(label, dir.join("old"))), "{dirs:?}");
            let inputs = overwrite_protected_inputs(&args);
            assert!(inputs.contains(&file.to_path_buf()), "{inputs:?}");
            args
        };

        let (new, old) = (dir.join("new/Cargo.toml"), dir.join("old/Cargo.toml"));
        let manifests = [
            "--manifest-path".as_ref(),
            new.as_os_str(),
            "--baseline-manifest-path".as_ref(),
            old.as_os_str(),
            "--proof-dir=proof".as_ref(),
        ];
        protects(&manifests, "baseline manifest directory", &old);

        let request = request(|r| {
            r["baseline"]["compilation"]["source_files"] = json!(["lib.rs", "table"]);
        });
        let request_file = dir.join("request.json");
        fs::write(&request_file, serde_json::to_vec(&request).unwrap()).unwrap();
        let table = dir.join("old/table");
        let options = [
            "--request".as_ref(),
            request_file.as_os_str(),
            "--receipt-out".as_ref(),
            table.as_os_str(),
        ];
        let args = protects(&options, "baseline source root", &table);
        let error = validate_receipt_out_pre_stage(&args, None).unwrap_err();
        assert!(error.contains("aliases verification input"), "{error}");
    }

    #[test]
    fn errors_say_that_they_are_about_the_baseline() {
        let report = json!({"status": "unsupported", "unsupported": [{"path": "f"}]});
        let about = |detail: &str| about_baseline(error("unsupported", "capture", detail)).detail;
        let detail: Value = serde_json::from_str(&about(&report.to_string())).unwrap();
        assert_eq!(detail["unsupported"], report["unsupported"]);
        assert_eq!(detail["program"], "baseline");
        assert_eq!(about("no space"), "cannot capture the baseline: no space");

        // Cargo errors have the same hints as for the other manifest.
        let hint = |detail| hint_for_failure("unsupported", "cargo", &about(detail)).unwrap();
        let missing = "cannot inspect Cargo manifest old/Cargo.toml";
        assert_eq!(
            hint(missing),
            "Pass `--baseline-manifest-path path/to/Cargo.toml` pointing to an existing library \
             crate manifest."
        );
        let overrides = "compiler overrides need an explicit configured compilation \
                         (config.toml: table [build]; in /home/dev/.cargo)";
        assert!(hint(overrides).contains("CARGO_HOME=$(mktemp -d)"));
    }

    #[test]
    fn programs_with_another_profile_are_unsupported() {
        assert!(check_profile_version(2, "the baseline").is_ok());
        for version in [1, 3] {
            let error = check_profile_version(version, "the baseline").unwrap_err();
            assert_eq!((error.status, error.phase), ("unsupported", "capture"));
            assert!(error.detail.contains(&format!("version {version}")), "{}", error.detail);
        }
    }

    #[test]
    fn requests_without_a_baseline_keep_their_encoding() {
        let request = request(|r| {
            r.as_object_mut().unwrap().remove("baseline");
        });
        assert!(serde_json::to_value(&request).unwrap().get("baseline").is_none());
    }

    #[test]
    fn claims_apply_the_specification_to_the_baseline() {
        assert_eq!(claim_parts("Spec.specs", false), (String::new(), "_root_.Spec.specs".into()));
        assert_eq!(
            claim_parts("Spec.specs", true),
            (
                "import Captured.Baseline\n".into(),
                "(_root_.Spec.specs _root_.Captured.Baseline.program)".into()
            )
        );
    }
}
