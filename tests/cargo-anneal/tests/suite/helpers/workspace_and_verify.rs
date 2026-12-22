// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Toolchain discovery, workspace staging, and verify invocation helpers.

use std::{
    env,
    ffi::{OsStr, OsString},
    fs,
    path::{Path, PathBuf},
    sync::OnceLock,
    time::Duration,
};

use anneal_testkit::{
    ExecutedRun, Invocation, SharedOleanCache, StagedWorkspace, ToolchainEnv, ToolchainMode,
    VerifyReceipt, WorkspaceBuilder, workspace::Building,
};
use sha2::{Digest, Sha256};

/// Per-invocation timeout for end-to-end `cargo-anneal` runs. Pinned runs
/// decide each target with both `TrustedBoundary.lean` replay and the NDJSON
/// comparator, which together take about 1.5 times as long as replay alone.
pub const DEFAULT_TIMEOUT: Duration = Duration::from_secs(300);

pub const SCALAR_SPEC: &str =
    include_str!("../../../../../trusted/cargo-anneal/assets/scalar/Spec.lean");
pub const SCALAR_PROOF: &str =
    include_str!("../../../../../trusted/cargo-anneal/assets/scalar/Proof.lean");
pub const SCALAR_SOURCE: &str =
    include_str!("../../../../../trusted/cargo-anneal/assets/scalar/lib.rs");
pub const SCALAR_UNSUPPORTED: &str = include_str!("../../../../corpora/scalar/unsupported.rs");
pub const SCALAR_DEPENDENCY: &str = include_str!("../../../../corpora/scalar/dependency.rs");

/// Returns the cached workspace toolchain paths, discovering the workspace
/// `cargo-anneal-test-bin` binary alongside ambient or sibling `capture`,
/// `lean`, and `sysroot` paths.
pub fn workspace_tools() -> &'static ToolchainEnv {
    static TOOLS: OnceLock<ToolchainEnv> = OnceLock::new();
    TOOLS.get_or_init(|| {
        let cli_bin = PathBuf::from(env!("CARGO_BIN_EXE_cargo-anneal-test-bin"));
        ToolchainEnv::resolve(ToolchainMode::WorkspaceBuild {
            cli_bin: Some(cli_bin),
            capture_bin: None,
            auditor_bin: None,
        })
        .expect("resolve workspace toolchain environment")
    })
}

/// Returns the `anneal/` workspace crate root.
pub fn anneal_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("canonicalize anneal root")
}

/// Returns the declarative corpus root (`anneal/tests/corpora`).
pub fn corpora_dir() -> PathBuf {
    anneal_root().join("tests/corpora")
}

/// Returns a path inside `anneal/tests/corpora`.
pub fn corpus_path(rel: &str) -> PathBuf {
    corpora_dir().join(rel)
}

/// Computes lowercase hex SHA-256 of `bytes`.
pub fn sha256_hex(bytes: &[u8]) -> String {
    let mut hasher = Sha256::new();
    hasher.update(bytes);
    format!("{:x}", hasher.finalize())
}

/// Creates a new isolated workspace builder with the suite's default timeout.
pub fn new_workspace(prefix: &str) -> WorkspaceBuilder<Building> {
    WorkspaceBuilder::new(prefix, DEFAULT_TIMEOUT).expect("create workspace builder")
}

/// Stages all `(relative_path, bytes)` entries into a fresh `StagedWorkspace`.
pub fn stage_work_files(prefix: &str, files: &[(&str, &[u8])]) -> StagedWorkspace {
    let mut builder = new_workspace(prefix);
    for (rel, bytes) in files {
        builder.write_work_file(rel, bytes).expect("write work file");
    }
    builder.stage().expect("stage workspace")
}

/// Returns whether `args` already choose a `.olean` source or a Lean policy.
fn has_cache_override<'a>(args: impl IntoIterator<Item = &'a OsStr>) -> bool {
    args.into_iter().any(|a| {
        let s = a.to_string_lossy();
        matches!(
            s.as_ref(),
            "--no-cache"
                | "--prebuilt-dir"
                | "--olean-cache-dir"
                | "--no-rebuild-bundled"
                | "--allow-unpinned-lean"
                | "--lean-memory-mb"
        ) || s.starts_with("--prebuilt-dir=")
            || s.starts_with("--olean-cache-dir=")
            || s.starts_with("--lean-memory-mb=")
    })
}

/// Returns the persistent test `.olean` cache as `verify` arguments.
///
/// The supervisor clears the environment of every child, and `verify` keeps no
/// `.olean` cache without a `HOME`. Without this cache or a prebuilt bundle,
/// each call compiles the bundled `Trusted.*`, `Anneal.*`, and inspector
/// modules again.
fn shared_olean_cache_args() -> Vec<OsString> {
    static CACHE: OnceLock<Option<SharedOleanCache>> = OnceLock::new();
    match CACHE.get_or_init(|| SharedOleanCache::shared().ok()) {
        Some(cache) => vec!["--olean-cache-dir".into(), cache.olean_cache_dir().into()],
        None => Vec::new(),
    }
}

/// Runs `cargo-anneal verify` via `StagedWorkspace::run_verify` using `&str`
/// arguments, propagating workspace tool flags (`--capture`, `--sysroot`,
/// `--lean`). Reuses the shared `.olean` cache unless `args` make a choice of
/// their own or `run_verify` adds a prebuilt bundle.
pub fn run_verify_strs(staged: &StagedWorkspace, args: &[&str]) -> ExecutedRun<VerifyReceipt> {
    let tools = workspace_tools();
    let cache_args =
        if tools.prebuilt_dir.is_some() || has_cache_override(args.iter().map(OsStr::new)) {
            Vec::new()
        } else {
            shared_olean_cache_args()
        };
    let os_args: Vec<&OsStr> =
        cache_args.iter().map(OsString::as_os_str).chain(args.iter().map(OsStr::new)).collect();
    staged.run_verify(tools, &os_args).expect("execute cargo-anneal verify")
}

/// Constructs a `cargo-anneal verify` [`Invocation`] pinned to test tools.
pub fn verify_invocation(args: &[&OsStr]) -> Invocation {
    let tools = workspace_tools();
    let cli = tools.cli.as_deref().expect("workspace cli binary");
    let capture = tools.capture.as_deref().expect("workspace capture binary");
    let mut inv = Invocation::new(cli, &["verify", "--format", "json"])
        .arg("--capture")
        .arg(capture)
        .arg("--lean")
        .arg(&tools.lean)
        .arg("--sysroot")
        .arg(&tools.sysroot);
    for arg in args {
        inv = inv.arg(arg);
    }
    inv
}

/// Forwards host env vars needed by `cargo metadata` in shortcut runs while
/// isolating `CARGO_HOME` to a clean directory under the test's staged
/// workspace so ambient developer `~/.cargo/config.toml` cannot pollute tests.
pub fn with_host_cargo_env(staged: &StagedWorkspace, mut inv: Invocation) -> Invocation {
    for key in ["PATH", "HOME", "RUSTUP_HOME", "TMPDIR"] {
        if let Some(val) = env::var_os(key) {
            inv = inv.env(key, val);
        }
    }
    let cargo_home = staged.root_dir().join("cargo-home");
    fs::create_dir_all(&cargo_home).expect("create isolated CARGO_HOME");
    inv.env("CARGO_HOME", cargo_home)
}

/// Executes a pre-built `verify` command and parses its Schema v3 receipt.
///
/// An invocation that does not choose a `.olean` source gets the workspace's
/// prebuilt bundle, or else the shared `.olean` cache. One that forwards `HOME`
/// already has the cache under it.
pub fn run_verify_inv(staged: &StagedWorkspace, inv: &Invocation) -> ExecutedRun<VerifyReceipt> {
    let sets_env = |key: &str| inv.environment.contains_key(OsStr::new(key));
    let olean_args = if inv.arguments.first().is_none_or(|a| a != OsStr::new("verify"))
        || has_cache_override(inv.arguments.iter().map(OsString::as_os_str))
        || sets_env("XDG_CACHE_HOME")
        || sets_env("ANNEAL_OLEAN_CACHE_DIR")
    {
        Vec::new()
    } else if let Some(pb) = &workspace_tools().prebuilt_dir {
        vec![OsString::from("--prebuilt-dir"), pb.into()]
    } else if sets_env("HOME") {
        Vec::new()
    } else {
        shared_olean_cache_args()
    };
    let mut effective = inv.clone();
    if !olean_args.is_empty() {
        effective.arguments.splice(1..1, olean_args);
    }
    let raw = staged.exec(&effective).expect("execute cargo-anneal verify");
    let receipt = VerifyReceipt::from_json_slice(&raw.process.stdout).unwrap_or_else(|err| {
        panic!("parse verify receipt failed: {err}\n{}", raw.process.describe())
    });
    ExecutedRun { output: receipt, process: raw.process }
}

/// Wraps [`SCALAR_SPEC`]'s copyright header around `imports` and `decls`.
pub fn lean_source(imports: &str, declarations: &str) -> String {
    let (header, _) = SCALAR_SPEC.split_once("module\nprelude").expect("scalar Spec.lean header");
    format!("{header}prelude\n{imports}\n\n{declarations}\n")
}

/// Wraps [`SCALAR_SPEC`]'s copyright header in a `module`-mode Lean source.
pub fn lean_module_source(imports: &str, declarations: &str) -> String {
    let (header, _) = SCALAR_SPEC.split_once("module\nprelude").expect("scalar Spec.lean header");
    format!("{header}module\nprelude\n{imports}\n\n{declarations}\n")
}
