// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Shared toolchain, cache, request-runner, and receipt-assertion helpers for
//! `profile_v2_e2e` submodules.

use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::OnceLock,
};

use anneal_testkit::{
    SharedOleanCache, ToolchainEnv, ToolchainMode, VerifyReceipt, VerifySuccessReceipt,
    assert_rejected, assert_verified_untainted, no_std_sysroot,
};
use serde_json::{Value, json};
use tempfile::TempDir;

/// Capture refusal for bodies mixing reference and raw-pointer locals.
pub(crate) const MIXED_REFS_AND_RAW_PTRS: &str = "body mixes reference and raw-pointer locals";

pub(crate) fn tools() -> &'static ToolchainEnv {
    static TOOLS: OnceLock<ToolchainEnv> = OnceLock::new();
    TOOLS.get_or_init(|| {
        ToolchainEnv::resolve(ToolchainMode::WorkspaceBuild {
            cli_bin: Some(PathBuf::from(env!("CARGO_BIN_EXE_cargo-anneal-test-bin"))),
            capture_bin: None,
            auditor_bin: None,
        })
        .expect("resolve Profile v2 e2e toolchain coordinates")
    })
}

pub(crate) fn shared_cache() -> &'static SharedOleanCache {
    static CACHE: OnceLock<SharedOleanCache> = OnceLock::new();
    CACHE.get_or_init(|| {
        SharedOleanCache::shared().expect("initialize persistent shared OleanCache")
    })
}

pub(crate) struct VerifyOutcome {
    pub(crate) name: String,
    pub(crate) receipt: VerifyReceipt,
    pub(crate) output: Output,
}

// The redb pair may be assembled across processes. Apply these same
// checks to a saved receipt after parsing it through VerifyReceipt.
pub(crate) fn check_claim(
    name: &str,
    verified: &VerifySuccessReceipt,
    expected_status: &str,
    warnings: &[&str],
) {
    assert_eq!(verified.status, expected_status, "{}: {:?}", name, verified);
    assert_eq!(verified.audit["exactType"], true, "{}: {}", name, verified.audit);
    assert_eq!(verified.audit["replay"], true, "{}: {}", name, verified.audit);
    let codes: Vec<_> = verified.spec_warnings.iter().map(|w| &w["code"]).collect();
    assert_eq!(codes, warnings, "{}: {:?}", name, verified.spec_warnings);
    assert_eq!(verified.audit["axioms"], json!(["propext"]), "{}: {}", name, verified.audit);
}

pub(crate) const PROFILE_V2_LABEL: &str = "experimental Profile v2 MIR semantics";
pub(crate) const PROFILE_V2_MARKERS: &[&str] = &[
    "no aliasing model",
    "raw-pointer arguments are assumed to carry provenance",
    "including those of unsafe functions",
    "if it is a non-zero-sized mutable reference with provenance",
    "decode to a valid value of the pointee type",
    "Vec/Box heap buffers owned by the arguments are assumed to form a tree",
    "Rust's unique-ownership invariant",
    "zero-capacity and zero-sized handles that carry provenance",
];

pub(crate) fn check_profile_v2(name: &str, verified: &VerifySuccessReceipt) {
    let semantics =
        verified.assumptions.iter().find(|a| a.starts_with(PROFILE_V2_LABEL)).unwrap_or_else(
            || panic!("{}: missing Profile v2 assumption: {:?}", name, verified.assumptions),
        );
    for &needle in PROFILE_V2_MARKERS {
        assert!(semantics.contains(needle), "{}: {needle:?} not in {semantics:?}", name);
    }
    assert_eq!(
        verified.correspondence_provenance["applicable"], false,
        "{}: {}",
        name, verified.correspondence_provenance
    );
}

impl VerifyOutcome {
    pub(crate) fn expect_ok(&self, expected_status: &str) {
        self.expect_ok_with_warnings(expected_status, &[]);
    }

    /// Like `expect_ok`, for a specification that the audit warns about with
    /// exactly the codes `warnings`.
    pub(crate) fn expect_ok_with_warnings(&self, expected_status: &str, warnings: &[&str]) {
        assert_eq!(
            self.output.status.code(),
            Some(0),
            "{} failed unexpectedly:\nstdout:\n{}\nstderr:\n{}",
            self.name,
            String::from_utf8_lossy(&self.output.stdout),
            String::from_utf8_lossy(&self.output.stderr)
        );
        let verified = assert_verified_untainted(&self.receipt).unwrap_or_else(|error| {
            panic!(
                "{}: {error}\nstdout:\n{}",
                self.name,
                String::from_utf8_lossy(&self.output.stdout)
            )
        });
        check_claim(&self.name, verified, expected_status, warnings);
    }

    /// Profile v2 receipts must disclose the assumptions `ValidEntryArgsV2`
    /// and the missing aliasing model place on callers, and must not claim
    /// `lean-miri` correspondence.
    pub(crate) fn expect_profile_v2_assumptions(&self) {
        let VerifyReceipt::Verified(verified) = &self.receipt else {
            panic!("{}: expected verified receipt, got {:?}", self.name, self.receipt);
        };
        check_profile_v2(&self.name, verified);
    }

    pub(crate) fn expect_proof_failed(&self) {
        assert_eq!(
            self.output.status.code(),
            Some(1),
            "{} must fail closed:\nstdout:\n{}\nstderr:\n{}",
            self.name,
            String::from_utf8_lossy(&self.output.stdout),
            String::from_utf8_lossy(&self.output.stderr)
        );
        assert_rejected(&self.receipt, "proof_failed", Some("audit"), "").unwrap_or_else(|error| {
            panic!(
                "{}: {error}\nstdout:\n{}",
                self.name,
                String::from_utf8_lossy(&self.output.stdout)
            )
        });
    }

    pub(crate) fn expect_capture_refused(&self, needle: &str) {
        assert_eq!(
            self.output.status.code(),
            Some(1),
            "{} must fail closed:\nstdout:\n{}\nstderr:\n{}",
            self.name,
            String::from_utf8_lossy(&self.output.stdout),
            String::from_utf8_lossy(&self.output.stderr)
        );
        assert_rejected(&self.receipt, "unsupported", Some("capture"), needle).unwrap_or_else(
            |error| {
                panic!(
                    "{}: {error}\nstdout:\n{}",
                    self.name,
                    String::from_utf8_lossy(&self.output.stdout)
                )
            },
        );
    }
}

pub(crate) fn run_request(dir: &Path, name: &str, request: &Value) -> VerifyOutcome {
    run_request_with_args(dir, name, request, &[])
}

/// Like [`run_request`], but appends `extra_args` to the `cargo-anneal verify`
/// command line.
///
/// If CI installs no library for the target of the request, the crate must be
/// `no_std` and gets a `core` that is compiled from source.
pub(crate) fn run_request_with_args(
    dir: &Path,
    name: &str,
    request: &Value,
    extra_args: &[&str],
) -> VerifyOutcome {
    let tools = tools();
    // A request without a target is for the host.
    let target = request["compilation"]["target"].as_str().unwrap_or("x86_64-unknown-linux-gnu");
    let sysroot = no_std_sysroot(&tools.sysroot, target);
    let cache = shared_cache();
    let cli = tools.cli.as_deref().expect("resolved cargo-anneal binary");
    let capture = tools
        .capture
        .as_deref()
        .expect("resolved anneal-rustc-capture binary; build it before running this test");

    let req_path = dir.join(format!("{name}.json"));
    fs::write(&req_path, serde_json::to_vec_pretty(request).unwrap()).unwrap();
    let artifacts = dir.join(format!("artifacts-{name}"));
    let mut cmd = Command::new(cli);
    cmd.current_dir(dir)
        .env("HOME", cache.home_dir())
        .env("XDG_CACHE_HOME", cache.xdg_cache_home())
        .args(["verify", "--format", "json"])
        .arg("--capture")
        .arg(capture)
        .arg("--lean")
        .arg(&tools.lean)
        .arg("--sysroot")
        .arg(&sysroot)
        .arg("--request")
        .arg(&req_path)
        .arg("--artifacts")
        .arg(&artifacts);
    if let Some(pb) = &tools.prebuilt_dir {
        cmd.arg("--prebuilt-dir").arg(pb);
    }
    cmd.args(extra_args);
    let output = cmd.output().unwrap_or_else(|e| panic!("failed to run {name}: {e}"));
    let receipt = VerifyReceipt::from_json_slice(&output.stdout).unwrap_or_else(|e| {
        panic!(
            "{name} did not emit valid Schema v3 JSON receipt: {e}\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    });
    VerifyOutcome { name: name.to_owned(), receipt, output }
}

pub(crate) fn structs_request(
    rust_dir: &Path,
    lean_dir: &Path,
    crate_name: &str,
    scope: Value,
) -> Value {
    json!({
        "schema_version": 1,
        "compilation": {
            "source_root": rust_dir.to_str().unwrap(),
            "crate_root": "lib.rs",
            "crate_name": crate_name,
            "edition": "2021",
            "target": "x86_64-unknown-linux-gnu",
            "cfg": [],
            "source_files": ["lib.rs"]
        },
        "scope": scope,
        "proof": {
            "source_root": lean_dir.to_str().unwrap(),
            "specification": "Spec.specs",
            "theorem": "Proof.verify",
            "sources": [
                {"module": "Spec", "path": "Spec.lean", "role": "specification"},
                {"module": "Proof", "path": "Proof.lean", "role": "proof"}
            ]
        }
    })
}

pub(crate) const X86_64: &str = "x86_64-unknown-linux-gnu";

/// Verify all functions of a one-file crate on x86-64.
pub(crate) fn verify_crate(name: &str, lib: &str, spec: &str, proof: &str) -> VerifyOutcome {
    verify_crate_for(X86_64, name, lib, spec, proof, &[])
}

/// Like [`verify_crate`], but for `target`, and with more arguments for
/// `cargo-anneal verify`.
pub(crate) fn verify_crate_for(
    target: &str,
    name: &str,
    lib: &str,
    spec: &str,
    proof: &str,
    args: &[&str],
) -> VerifyOutcome {
    let dir = TempDir::new().unwrap();
    let rust_dir = dir.path().join("rust");
    let lean_dir = dir.path().join("lean");
    fs::create_dir_all(&rust_dir).unwrap();
    fs::create_dir_all(&lean_dir).unwrap();
    fs::write(rust_dir.join("lib.rs"), lib).unwrap();
    fs::write(lean_dir.join("Spec.lean"), spec).unwrap();
    fs::write(lean_dir.join("Proof.lean"), proof).unwrap();
    let crate_name = name.replace('-', "_");
    let mut request = structs_request(&rust_dir, &lean_dir, &crate_name, json!({"kind": "crate"}));
    request["compilation"]["target"] = json!(target);
    run_request_with_args(dir.path(), name, &request, args)
}

#[cfg(unix)]
pub(crate) fn expect_proof_failed_rejects_resource_limit_reasons() {
    use std::os::unix::process::ExitStatusExt;

    let make_outcome = |reason: Option<&str>| {
        let mut raw = json!({
            "schema_version": 3,
            "taint_reasons": [],
            "elaboration_sandbox": "linux_bwrap",
            "status": "proof_failed",
            "phase": "audit",
            "detail": "limit exceeded",
            "artifacts": null
        });
        if let Some(r) = reason {
            raw["reason"] = json!(r);
        }
        let stdout = serde_json::to_vec(&raw).unwrap();
        let receipt = VerifyReceipt::from_json_slice(&stdout).unwrap();
        VerifyOutcome {
            name: format!("synthetic-{reason:?}"),
            receipt,
            output: Output {
                status: std::process::ExitStatus::from_raw(1 << 8),
                stdout,
                stderr: Vec::new(),
            },
        }
    };

    // Ordinary `proof_failed` (absent `reason`) is credited.
    make_outcome(None).expect_proof_failed();

    // Resource-limit `proof_failed` must panic instead of crediting a kill.
    for reason in ["heartbeat_limit_exceeded", "recursion_depth_exceeded"] {
        let outcome = make_outcome(Some(reason));
        let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            outcome.expect_proof_failed();
        }));
        assert!(res.is_err(), "expect_proof_failed must refuse reason={reason}");
    }
}
