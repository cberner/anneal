// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Shared capture harness and assertion helpers for `typed_capture`.

use std::{
    fmt::Write as _,
    path::{Path, PathBuf},
    process::{Command, Output},
};

use anneal_testkit::captured_lean::trusted_lean_lib;
use serde_json::Value;
use sha2::{Digest, Sha256};

pub(crate) fn sysroot() -> PathBuf {
    anneal_testkit::default_rust_sysroot().expect("resolve pinned compiler sysroot")
}

pub(crate) fn sha256_hex(bytes: &[u8]) -> String {
    let mut hex = String::with_capacity(64);
    for byte in Sha256::digest(bytes) {
        let _ = write!(&mut hex, "{byte:02x}");
    }
    hex
}

pub(crate) struct Capture {
    pub(crate) directory: tempfile::TempDir,
    pub(crate) source: PathBuf,
    pub(crate) output: PathBuf,
}

impl Capture {
    pub(crate) fn new(source: &[u8]) -> Self {
        let directory = tempfile::tempdir().expect("create capture fixture");
        let source_path = directory.path().join("input.rs");
        std::fs::write(&source_path, source).expect("write capture fixture");
        let output = directory.path().join("output");
        Self { directory, source: source_path, output }
    }

    pub(crate) fn command(&self) -> Command {
        self.command_with("session", true)
    }

    pub(crate) fn command_with(&self, crate_name: &str, declare_source: bool) -> Command {
        self.command_in(&sysroot(), crate_name, declare_source)
    }

    pub(crate) fn command_in(
        &self,
        sysroot: &Path,
        crate_name: &str,
        declare_source: bool,
    ) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"));
        command
            .current_dir(self.directory.path())
            .arg("capture")
            .arg("--crate-root")
            .arg(&self.source)
            .arg(format!("--crate-name={crate_name}"))
            .arg("--target=x86_64-unknown-linux-gnu")
            .arg("--out-dir")
            .arg(&self.output)
            .arg("--sysroot")
            .arg(sysroot);
        if declare_source {
            command.arg("--source-file").arg(&self.source);
        }
        command
    }

    pub(crate) fn selected_command(&self) -> Command {
        let mut command = self.command();
        command.arg("--select=selected");
        command
    }

    pub(crate) fn lean_source(&self) -> String {
        std::fs::read_to_string(self.output.join("Captured.lean")).expect("read Captured.lean")
    }

    pub(crate) fn manifest(&self) -> Value {
        serde_json::from_slice(
            &std::fs::read(self.output.join("capture.json")).expect("read capture manifest"),
        )
        .expect("parse capture manifest")
    }

    pub(crate) fn assert_no_capture_artifacts(&self) {
        for name in ["capture.json", "Captured.lean"] {
            assert!(
                std::fs::symlink_metadata(self.output.join(name)).is_err(),
                "capture artifact {name} exists after failure"
            );
        }
    }
}

/// Capture `selected` in `source` under `--panic=abort` and return the
/// operation of every `core_call` in the captured bodies, in order.
pub(crate) fn selected_core_calls(source: &str) -> Vec<Value> {
    let fixture = Capture::new(source.as_bytes());
    let out = fixture.selected_command().arg("--panic=abort").output().unwrap();
    assert!(out.status.success(), "{source}\n{}\n{}", stdout(&out), stderr(&out));
    core_calls(&fixture.manifest())
}

/// The operation of every `core_call` in the bodies of `manifest`, in order.
pub(crate) fn core_calls(manifest: &Value) -> Vec<Value> {
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    bodies
        .iter()
        .flat_map(|body| body["blocks"].as_array().unwrap())
        .map(|block| &block["terminator"])
        .filter(|terminator| terminator["kind"] == "core_call")
        .map(|terminator| terminator["op"].clone())
        .collect()
}

/// Assert that capturing `selected` in `source` under `--panic=abort` is
/// refused with a reason that contains `needle`.
pub(crate) fn assert_selected_refused(source: &str, needle: &str) {
    let fixture = Capture::new(source.as_bytes());
    let output = fixture.selected_command().arg("--panic=abort").output().unwrap();
    assert_refused(source, &fixture, &output, needle);
}

/// The right-hand side of `abbrev {name} : Trusted.MirAst.MirTy` in a
/// rendered capture, which names each struct and enum type once.
pub(crate) fn ty_def_rhs<'a>(lean: &'a str, name: &str) -> &'a str {
    let header = format!("abbrev {name} : Trusted.MirAst.MirTy :=\n  ");
    let start = lean.find(&header).unwrap_or_else(|| panic!("{header}: {lean}")) + header.len();
    &lean[start..start + lean[start..].find("\n\n").unwrap_or(lean.len() - start)]
}

/// The name of the first type definition in a rendered capture whose
/// right-hand side contains `needle`.
pub(crate) fn ty_def_named(lean: &str, needle: &str) -> String {
    lean.match_indices("abbrev ty_")
        .map(|(at, _)| {
            let name_end = at + 7 + lean[at + 7..].find(' ').unwrap();
            lean[at + 7..name_end].to_owned()
        })
        .find(|name| ty_def_rhs(lean, name).contains(needle))
        .unwrap_or_else(|| panic!("no type definition contains {needle}: {lean}"))
}

pub(crate) fn stdout(output: &Output) -> String {
    String::from_utf8_lossy(&output.stdout).into_owned()
}

pub(crate) fn stderr(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).into_owned()
}

pub(crate) fn status(output: &Output) -> Value {
    serde_json::from_slice(&output.stdout).expect("typed capture returns one JSON status")
}

/// Compile `Captured.lean` against its required `Trusted.*` modules with the
/// pinned `lean` executable under its default `maxRecDepth` whenever all
/// required `../../trusted/lean` source files are present in the tree (all
/// local and full-workspace CI runs; inside Nix's isolated
/// `rustcCaptureSourceFiles` derivation `../lean` is absent, and inside
/// `anneal-rustc-capture-ops` only `Trusted/MirAst*` is mounted so Profile v3
/// captures importing `Trusted.MirSemantics.State` skip Lean compilation there
/// and are compiled in full-workspace runs instead).
pub(crate) fn compile_captured_lean_if_trusted_sources_present(
    captured_lean: &std::path::Path,
) -> bool {
    let lean_src_root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../trusted/lean");
    let captured_src = std::fs::read_to_string(captured_lean).expect("read Captured.lean");
    let needs_mir_semantics = captured_src.contains("import Trusted.MirSemantics.State");
    // A capture for a target with another data layout than the default one
    // imports the module that declares the default.
    let needs_boundary = captured_src.contains("import Trusted.MirSemantics.Boundary");
    let mut modules = vec!["Trusted/MirAst"];
    if needs_mir_semantics {
        modules.push("Trusted/MirSemantics/State");
    }
    if needs_boundary {
        modules.push("Trusted/MirSemantics/Boundary");
    }
    if !modules.iter().all(|rel| lean_src_root.join(format!("{rel}.lean")).is_file()) {
        return false;
    }

    let lean_bin = anneal_testkit::default_lean_path().expect("resolve pinned Lean executable");
    let trusted_lib = trusted_lean_lib(&lean_bin, &modules);
    let stage = tempfile::tempdir().expect("create temporary Lean build directory");
    let lean_lib = stage.path();
    let lean_path = std::env::join_paths([lean_lib, trusted_lib.as_path()]).unwrap();

    let captured_dir = captured_lean.parent().expect("Captured.lean parent");
    let shard_dir = captured_dir.join("Captured");
    if shard_dir.is_dir() {
        let mut shards: Vec<_> = std::fs::read_dir(&shard_dir)
            .unwrap()
            .filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| p.extension().is_some_and(|ext| ext == "lean"))
            .collect();
        shards.sort();
        std::fs::create_dir_all(lean_lib.join("Captured")).unwrap();
        for shard_src in shards {
            let stem = shard_src.file_stem().unwrap().to_str().unwrap();
            let shard_olean = lean_lib.join(format!("Captured/{stem}.olean"));
            let out = Command::new(&lean_bin)
                .current_dir(captured_dir)
                .env("LEAN_PATH", &lean_path)
                .arg("-DwarningAsError=true")
                .arg("-o")
                .arg(&shard_olean)
                .arg(&shard_src)
                .output()
                .expect("invoke pinned lean on Captured shard");
            let combined = format!("{}{}", stdout(&out), stderr(&out));
            assert!(
                out.status.success(),
                "{} failed Lean compilation:\n{combined}",
                shard_src.display()
            );
        }
    }

    let captured_olean = lean_lib.join("Captured.olean");
    let out = Command::new(&lean_bin)
        .current_dir(captured_lean.parent().expect("Captured.lean parent"))
        .env("LEAN_PATH", &lean_path)
        .arg("-DwarningAsError=true")
        .arg("-o")
        .arg(&captured_olean)
        .arg(captured_lean)
        .output()
        .expect("invoke pinned lean on Captured.lean");
    let combined = format!("{}{}", stdout(&out), stderr(&out));
    assert!(
        !combined.contains("maximum recursion depth"),
        "Captured.lean hit recursion-depth limit:\n{combined}"
    );
    assert!(out.status.success(), "Captured.lean failed Lean compilation:\n{combined}");
    assert!(captured_olean.is_file());
    true
}

/// Assert that a fixture captured nothing and failed with `expected` in its
/// status JSON.
pub(crate) fn assert_refused(name: &str, fixture: &Capture, output: &Output, expected: &str) {
    assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
    let failure = status(output);
    assert!(failure.to_string().contains(expected), "{name}: expected {expected:?}, got {failure}");
    fixture.assert_no_capture_artifacts();
}

/// Check the primary reason for refusal of a selected item.
pub(crate) fn assert_unsupported_reason(
    name: &str,
    fixture: &Capture,
    output: &Output,
    needle: &str,
) {
    assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
    let failure = status(output);
    assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
    let reason = failure["unsupported"][0]["reason"].as_str().unwrap();
    assert!(reason.contains(needle), "{name}: expected {needle:?}, got {failure}");
    fixture.assert_no_capture_artifacts();
}

/// Capture the crate `source` and return its manifest and Lean source.
pub(crate) fn captured(source: &str, args: &[&str]) -> (Value, String) {
    let fixture = Capture::new(source.as_bytes());
    let out = fixture.command().arg("--scope=crate").args(args).output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    compile_captured_lean_if_trusted_sources_present(&fixture.output.join("Captured.lean"));
    (fixture.manifest(), fixture.lean_source())
}

/// Require that the crate `source` is not captured and return the reasons.
pub(crate) fn refused(source: &str, args: &[&str]) -> String {
    let fixture = Capture::new(source.as_bytes());
    let out = fixture.command().arg("--scope=crate").args(args).output().unwrap();
    assert_eq!(out.status.code(), Some(1), "{source}: {out:?}");
    let result = status(&out);
    assert_eq!(result["status"], "unsupported", "{source}: {result}");
    fixture.assert_no_capture_artifacts();
    result.to_string()
}

/// Checks that capture refuses each public function of `source`, one per line,
/// for the reason that `reasons` gives in the same order.
pub(crate) fn each_refused(source: &str, args: &[&str], reasons: &[(&str, &str)]) {
    let report = refused(source, &[args, &["--report-unsupported"]].concat());
    let functions = source.lines().filter_map(|line| {
        line.strip_prefix("pub fn ").or_else(|| line.strip_prefix("pub unsafe fn "))
    });
    let names: Vec<_> = functions.map(|f| f.split(['<', '(']).next().unwrap()).collect();
    assert_eq!(names, reasons.iter().map(|(name, _)| *name).collect::<Vec<_>>());
    for (name, reason) in reasons {
        let entry = format!(r#""path":"{name}","reason":""#);
        let start = report.find(&entry).unwrap_or_else(|| panic!("{name} is captured: {report}"));
        let end = report[start..].find("\"}").unwrap() + start;
        assert!(report[start..end].contains(reason), "{name}: {}", &report[start..end]);
    }
}

/// The body of the function `name` in a manifest.
pub(crate) fn body<'a>(manifest: &'a Value, name: &str) -> &'a Value {
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    let is = |b: &&Value| b["identity"] == format!("rust-path-v1::{name}");
    bodies.iter().find(is).unwrap_or_else(|| panic!("no body {name}"))
}

pub(crate) fn body_terminator_kinds(manifest: &Value, identity: &str) -> Vec<String> {
    let body = manifest["program"]["bodies"]
        .as_array()
        .unwrap()
        .iter()
        .find(|body| body["identity"] == identity)
        .unwrap_or_else(|| panic!("missing body {identity} in {manifest}"));
    body["blocks"]
        .as_array()
        .unwrap()
        .iter()
        .map(|block| block["terminator"]["kind"].as_str().unwrap().to_owned())
        .collect()
}

/// Collect every struct object (`"kind": "struct"`) in a manifest value.
pub(crate) fn collect_structs(v: &Value, out: &mut Vec<Value>) {
    match v {
        Value::Object(map) => {
            if map.get("kind").and_then(Value::as_str) == Some("struct") {
                out.push(v.clone());
            }
            for child in map.values() {
                collect_structs(child, out);
            }
        }
        Value::Array(items) => {
            for child in items {
                collect_structs(child, out);
            }
        }
        _ => {}
    }
}

pub(crate) fn assert_unsupported_location_audit(out: &Output, label: &str) {
    let out_str = stdout(out);
    let err_str = stderr(out);
    assert!(!out.status.success(), "expected {label} to fail closed:\n{out_str}\n{err_str}");
    let parsed: Value = serde_json::from_str(&out_str).unwrap_or_else(|e| {
        panic!("expected JSON unsupported report for {label} (not a compiler error): {e}\n{out_str}\n{err_str}")
    });
    assert_eq!(
        parsed.get("status").and_then(Value::as_str),
        Some("unsupported"),
        "expected status=unsupported for {label}: {out_str}"
    );
    let reasons_joined = parsed
        .get("diagnostics")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(Value::as_str)
        .chain(
            parsed
                .get("unsupported")
                .and_then(Value::as_array)
                .into_iter()
                .flatten()
                .filter_map(|entry| entry.get("reason").and_then(Value::as_str)),
        )
        .collect::<Vec<_>>()
        .join("\n");
    assert!(
        reasons_joined.contains("panic::Location")
            || reasons_joined.contains("caller locations depend on build paths")
            || reasons_joined.contains("#[track_caller]"),
        "expected CTFE audit reason mentioning caller location for {label}, got: {reasons_joined}\nfull={out_str}"
    );
}
