// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Replay proofs about captures of XXH3.
//!
//! Use an offline checkout of https://github.com/cberner/xxh3 at
//! 9a1ebc79489fdd846c5bf73cee808c26bb9219ed. From the Anneal root, run
//! `cargo run --locked -p anneal-itree-diff --example xxh3 -- /path/to/xxh3`
//! with the pinned Rust and Lean toolchains on x86_64 Linux. This replays x86
//! array loads, array stores and stripes on the whole crate. After the
//! checkout path, append one of these for other proofs:
//!
//! - `--word` selects only `xxh3::mul128_and_xor` and proves the result
//!   against its emitted program with WordProof.
//! - `--hash` checks the modules under `tests/xxh3/hash` that run the hash
//!   functions of the whole crate on every valid query. `HASH_PROOFS` and
//!   `NEON_PROOFS` list the ones that state results for each target. For
//!   x86_64 it also captures the three builds of `--no-std` and proves their
//!   results. For aarch64 it does the same for the build without the std
//!   feature.
//! - `--scalar` selects the 32 functions that use no vector registers and
//!   checks the modules of `SCALAR_PROOFS`, from the same directory.
//! - `--no-std` and one of `baseline`, `avx2` and `avx512f` captures the crate
//!   without the std feature, built with that x86 target feature. There the
//!   choice of the backend is made at compile time. The proof runs the two
//!   seeded hash functions up to the call that the build selects, for all
//!   inputs, and checks that the recorded feature covers it.
//!
//! `--target=aarch64-unknown-linux-gnu` captures `--word`, `--scalar` or
//! `--hash` for that target. It needs the target's standard library in the
//! pinned Rust toolchain. The captures of `--word` for the two targets differ
//! only in the `target` field of the program, which each run checks, and both
//! replay the same proofs. So do those of `--scalar`. The whole crate selects
//! its NEON functions instead of the x86 ones.
//!
//! `--target=x86_64-unknown-linux-musl` works in every mode, with the target's
//! standard library in the pinned Rust toolchain (`rustup target add`). Each
//! capture for it is the one for `x86_64-unknown-linux-gnu` except for the
//! `target` field, which each run checks. So the CPU feature detection, the
//! recorded target features and the panic strategy are the same, and all proofs
//! for the GNU target replay on it unchanged.
//!
//! `--target=aarch64-linux-android` works with `--hash`. Install the standard
//! library of the target with `rustup target add`. Its two captures are those
//! for `aarch64-unknown-linux-gnu` except for the `target` field, which each
//! run checks. The proofs of `NEON_PROOFS` replay on them unchanged, and the
//! modules of `ANDROID_PROOFS` state the results for the target.
//!
//! The same holds for `--target=aarch64-apple-darwin` and `APPLE_ARM64_PROOFS`.
//! It also holds for `--target=aarch64-pc-windows-msvc` and
//! `WINDOWS_ARM64_PROOFS`.
//!
//! The proofs of `--hash` and `--scalar` take about half an hour of
//! processor time, on up to three cores, and up to 4 GB of memory for one
//! module. The limits of these modes are therefore higher than those of the
//! others.
//!
//! Only the two pinned Rust files are staged. Only the three builds of
//! `--no-std` and the second one of `--hash` for an aarch64 target lack the std
//! feature. Every capture has one module so body indices remain stable. Check
//! the entire generated Lean file before running any proofs. No external build
//! scripts, prebuilt proofs or object files from xxh3 are used.

use std::{
    collections::HashSet,
    env, fs,
    num::NonZero,
    path::{Path, PathBuf},
    sync::{Condvar, Mutex},
    thread,
};

use anneal_itree_diff::{
    lean_trace_runner::{
        LeanTraceSession, build_capture_invocation_with_env, build_lean_invocation_with_env,
        expected_base_olean_rel_paths,
    },
    resolve_default_cache_root,
    rustc_runner::run_supervised_with_prefix,
    workspace_anneal_root,
};
use anneal_testkit::{Invocation, Termination};
use sha2::{Digest, Sha256};

const X86_64: &str = "x86_64-unknown-linux-gnu";
const AARCH64: &str = "aarch64-unknown-linux-gnu";
const X86_64_MUSL: &str = "x86_64-unknown-linux-musl";
const ANDROID: &str = "aarch64-linux-android";
const APPLE_ARM64: &str = "aarch64-apple-darwin";
const WINDOWS_ARM64: &str = "aarch64-pc-windows-msvc";

/// The scalar hash paths and the helpers they call, in source order. None of
/// them detects a CPU feature or uses a vector intrinsic.
const SCALAR: [&str; 32] = [
    "secret_window",
    "get_u32",
    "get_u64",
    "xxh64_avalanche",
    "xxh3_avalanche",
    "merge_accumulators",
    "scramble_accumulators_generic",
    "xorshift",
    "rrmxmx",
    "mul128_and_xor",
    "mix16",
    "mix32",
    "gen_secret_generic",
    "accumulate_stripe_generic",
    "hash64_0",
    "hash64_1to3",
    "hash64_4to8",
    "hash64_9to16",
    "hash64_0to16",
    "hash64_17to128",
    "hash64_129to240",
    "hash64_0to240",
    "hash64_large_generic",
    "hash128_0",
    "hash128_1to3",
    "hash128_4to8",
    "hash128_9to16",
    "hash128_0to16",
    "hash128_17to128",
    "hash128_129to240",
    "hash128_0to240",
    "hash128_large_generic",
];

/// The modules under `tests/xxh3/hash` that state results of `--hash` for the
/// x86_64 targets.
const HASH_PROOFS: &[&str] = &[
    "Result.ScalarTotal",
    "Result.Reference",
    "Result.Windows",
    "Result.Avx2",
    "Result.Avx512",
    "Result.NoStd",
    "Result.Public",
    "Result.Dispatch",
];

/// Those for aarch64.
const NEON_PROOFS: &[&str] = &[
    "Result.NeonWindows",
    "Result.Neon",
    "Result.NeonPublic",
    "Result.NeonDispatch",
    "Result.NeonNoStd",
];

/// Those for aarch64-linux-android. They import all of `NEON_PROOFS`.
const ANDROID_PROOFS: &[&str] = &["Result.Android"];

/// Those for aarch64-apple-darwin. They import all of `NEON_PROOFS`.
const APPLE_ARM64_PROOFS: &[&str] = &["Result.AppleArm64"];

/// Those for aarch64-pc-windows-msvc. They import all of `NEON_PROOFS`.
const WINDOWS_ARM64_PROOFS: &[&str] = &["Result.WindowsArm64"];

/// Those that need only the functions in `SCALAR`, for every target.
const SCALAR_PROOFS: &[&str] = &["Result.ScalarSelection"];

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Stripes,
    Word,
    Scalar,
    Hash,
    NoStd(Build),
}

/// How the crate is built.
#[derive(Clone, Copy, PartialEq)]
enum Build {
    Std,
    Baseline,
    Avx2,
    Avx512f,
}

impl Build {
    const NO_STD: [Self; 3] = [Self::Baseline, Self::Avx2, Self::Avx512f];

    fn target_feature(self) -> Option<&'static str> {
        match self {
            Self::Std | Self::Baseline => None,
            Self::Avx2 => Some("avx2"),
            Self::Avx512f => Some("avx512f"),
        }
    }

    /// The Lean module that `--hash` gives the capture.
    fn module(self) -> &'static str {
        match self {
            Self::Std => "Captured",
            Self::Baseline => "NoStdBaseline",
            Self::Avx2 => "NoStdAvx2",
            Self::Avx512f => "NoStdAvx512f",
        }
    }
}

/// The SHA-256 of the whole generated `Captured.lean`.
fn fingerprint(mode: Mode, build: Build, target: &str) -> &'static str {
    match (mode, build, target) {
        (Mode::Word, _, X86_64) => {
            "5b89ab9ab46978795b8cd9dfc931a854087d152fccfaa38a3291850fce89b26f"
        }
        (Mode::Word, _, AARCH64) => {
            "cd8f924f2d059a0bf0e4271829037add58bb3cacf04f4f397be7cd23392cc982"
        }
        (Mode::Scalar, _, X86_64) => {
            "890e65f83111969082490910e0b9defb96e1663527ffb2e455826f2257c1bab7"
        }
        (Mode::Scalar, _, AARCH64) => {
            "6b6a6b3828415248bce1a68e2d41016bc8752783a717ba3098a52336e11b08a5"
        }
        (_, Build::Std, X86_64) => {
            "832e2566515c723e6666fb25e1b3966ee98c07e4129f53d85e7070061e901379"
        }
        (_, Build::Baseline, X86_64) => {
            "88141cfd2cb507148cabaddba1d39e7c04d5ded1b3795ac2db0d5ff094090e70"
        }
        (_, Build::Avx2, X86_64) => {
            "1c45ef338f636de396232dc6ee1005063e003a0e30ca435df0d867fddcacd160"
        }
        (_, Build::Avx512f, X86_64) => {
            "f08096a999424ae6c41df3143caf1b13a81e9d7b8fc544d2eed67cd4067215ff"
        }
        (Mode::Hash, Build::Std, AARCH64) => {
            "c7ae609d1455f9d8c80f286f1cf1528f157baadf5910ebc238a6193631f1665d"
        }
        (Mode::Hash, Build::Baseline, AARCH64) => {
            "c2db6df5d98fcebe2d2c248f0bf2d2d0d0e7fe259dc071637a52695f3ec5fb61"
        }
        (Mode::Word, _, X86_64_MUSL) => {
            "6706251df8df5ad30fd4df466a772fba536d21254b1a3808bdeb80935bce185c"
        }
        (Mode::Scalar, _, X86_64_MUSL) => {
            "65ae9f4076735f5af1b9234fc9e8f4c6c25705139776a2d4f1f31978c43a54b7"
        }
        (_, Build::Std, X86_64_MUSL) => {
            "4de80d0a3b3ef9bc49287db72415fe9e56bfc64f72c5dedc7585a9611b3cd3cb"
        }
        (_, Build::Baseline, X86_64_MUSL) => {
            "22e239f49342cc5addc8f3b516fec100d528b557053e149266402fbb22e14de6"
        }
        (_, Build::Avx2, X86_64_MUSL) => {
            "32d818e046a41766449ed89348cf6959ac57fa156ef1a20340e41c99a46925f6"
        }
        (_, Build::Avx512f, X86_64_MUSL) => {
            "408b386c5b322a7953783d3bc874f6c3fecf147c064c03de008bc6bc59896743"
        }
        (Mode::Hash, Build::Std, ANDROID) => {
            "ac745d34a840bbb42db02600a091ea450440fe99e2882ff8105a746bbb53a4a3"
        }
        (Mode::Hash, Build::Baseline, ANDROID) => {
            "33a1265ecf0b8c535f2e855b14a666c89a3a9ab11ab9776b9a2816162a8d9f70"
        }
        (_, _, ANDROID) => panic!("{target} needs --hash"),
        (Mode::Hash, Build::Std, APPLE_ARM64) => {
            "5ad93614396ba9d0526bd7f3d9da19db2a9bc5f3fcd2cbf8c7adadd3ee98582c"
        }
        (Mode::Hash, Build::Baseline, APPLE_ARM64) => {
            "cd57455ff176439bbccdee0d3c6bab5f710884c17852b3da0f426151cbb84842"
        }
        (_, _, APPLE_ARM64) => panic!("{target} needs --hash"),
        (Mode::Hash, Build::Std, WINDOWS_ARM64) => {
            "bc88a679962546a1086b83d8ea4cdc0b835735536aa7b5ca68712014db1199f8"
        }
        (Mode::Hash, Build::Baseline, WINDOWS_ARM64) => {
            "0d16537a5d75b0d6f22aafa4890dcbd5fed8c4b0794ebd0b30fc0f150f6733da"
        }
        (_, _, WINDOWS_ARM64) => panic!("{target} needs --hash"),
        _ => panic!("{target} needs --word, --scalar or --hash"),
    }
}

fn pinned(path: &Path, expected: &str) -> Vec<u8> {
    let bytes = fs::read(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    assert_eq!(format!("{:x}", Sha256::digest(&bytes)), expected, "{}", path.display());
    bytes
}

fn execute(inv: &Invocation, dir: &Path, seconds: u64) -> Result<(), String> {
    let out = run_supervised_with_prefix("anneal-xxh3-", inv, Some(dir), seconds)
        .map_err(|e| e.to_string())?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    if !matches!(out.termination, Termination::Exited(s) if s.success()) {
        return Err(format!("{}\n{stdout}{stderr}", out.termination.describe()));
    }
    // Lean only warns about a proof with a gap.
    if stdout.contains("declaration uses `sorry`") {
        return Err(format!("a proof is incomplete\n{stdout}"));
    }
    print!("{stdout}");
    eprint!("{stderr}");
    Ok(())
}

fn run(inv: &Invocation, dir: &Path) {
    execute(inv, dir, 300).unwrap_or_else(|e| panic!("{e}"));
}

/// Whether the crate asks the processor for AVX2 and AVX-512F on this target.
/// `--hash` then replays [`HASH_PROOFS`], which cover every answer and the
/// builds of `--no-std`.
fn detects_x86_features(target: &str) -> bool {
    matches!(target, X86_64 | X86_64_MUSL)
}

/// The constructor of `Trusted.MirAst.CaptureTarget` that a capture names.
fn constructor(target: &str) -> &'static str {
    match target {
        X86_64 => "x86_64UnknownLinuxGnu",
        AARCH64 => "aarch64UnknownLinuxGnu",
        X86_64_MUSL => "x86_64UnknownLinuxMusl",
        ANDROID => "aarch64LinuxAndroid",
        APPLE_ARM64 => "aarch64AppleDarwin",
        WINDOWS_ARM64 => "aarch64PcWindowsMsvc",
        _ => panic!("unexpected target {target}"),
    }
}

/// Another target whose capture must differ only in the target it names.
fn twin(mode: Mode, target: &str) -> Option<&'static str> {
    match (mode, target) {
        (Mode::Word | Mode::Scalar, X86_64) => Some(AARCH64),
        (Mode::Word | Mode::Scalar, AARCH64) => Some(X86_64),
        (_, X86_64_MUSL) => Some(X86_64),
        (Mode::Hash, ANDROID) => Some(AARCH64),
        (Mode::Hash, APPLE_ARM64) => Some(AARCH64),
        (Mode::Hash, WINDOWS_ARM64) => Some(AARCH64),
        _ => None,
    }
}

/// Check that the capture for the other target is the same file except for
/// the target it names. With `execution_ignores_target` in
/// `theory/Anneal/MirSymExec/V2/Canaries/X86.lean`, the captured functions
/// then have the same results on both.
fn check_only_target_differs(mode: Mode, build: Build, target: &str, other: &str, captured: &str) {
    let own = constructor(target);
    assert_eq!(captured.matches(own).count(), 1);
    assert_eq!(
        format!("{:x}", Sha256::digest(captured.replace(own, constructor(other)))),
        fingerprint(mode, build, other)
    );
}

/// A Lean module which checks that the captures of `--hash` or `--scalar` are
/// for `target`, a 64-bit one. The results that this replay states are about
/// those captures.
fn target_check(builds: &[Build], target: &str) -> String {
    let modules = || builds.iter().map(|build| build.module());
    let imports: String = modules().map(|module| format!("import {module}\n")).collect();
    let checks: String = modules()
        .map(|module| {
            let target = constructor(target);
            format!(
                "example : {module}.program.target = .{target} ∧ \
                 {module}.program.pointerWidthBits = 64 := ⟨rfl, rfl⟩\n"
            )
        })
        .collect();
    imports + &checks
}

/// Capture the crate at `lib` and write the result as a module of `dir`.
fn capture(session: &LeanTraceSession, dir: &Path, mode: Mode, build: Build, target: &str) {
    let out = dir.join(format!("capture-{}", build.module()));
    let mut inv = build_capture_invocation_with_env(
        &session.capture_bin,
        &dir.join("lib.rs"),
        "xxh3",
        target,
        &out,
        &session.rust_sysroot,
        &session.dylib_search_path,
        &session.child_path,
        &[],
        Some(dir),
        |k| env::var_os(k),
    )
    .arg("--source-file")
    .arg(dir.join("xxh3.rs"));
    if build == Build::Std {
        inv = inv.arg("--cfg").arg("feature=\"std\"");
    }
    if let Some(feature) = build.target_feature() {
        inv = inv.arg("--target-feature").arg(feature);
    }
    let selected: &[&str] = match mode {
        Mode::Word => &["mul128_and_xor"],
        Mode::Scalar => &SCALAR,
        Mode::Stripes | Mode::Hash | Mode::NoStd(_) => &[],
    };
    for name in selected {
        inv = inv.arg("--select").arg(format!("xxh3::{name}"));
    }
    if selected.is_empty() {
        inv = inv.arg("--scope").arg("crate");
    }
    run(&inv.arg("--shard-min-bodies").arg("52"), dir);

    let record = fs::read(out.join("capture.json")).unwrap();
    let record: serde_json::Value = serde_json::from_slice(&record).unwrap();
    for part in ["configuration", "program"] {
        assert_eq!(record[part]["target_feature"].as_str(), build.target_feature(), "{part}");
    }
    let lean = pinned(&out.join("Captured.lean"), fingerprint(mode, build, target));
    let mut lean = String::from_utf8(lean).unwrap();
    if let Some(other) = twin(mode, target) {
        check_only_target_differs(mode, build, target, other, &lean);
    }
    let mut module = "Captured";
    if mode == Mode::Hash {
        // Several captures share one Lean session. Each has its own namespace.
        module = build.module();
        lean = lean.replace("Captured", module);
    }
    fs::write(dir.join(format!("{module}.lean")), lean).unwrap();
}

/// A Lean module that a proof needs, with its source under `base`.
struct Module {
    name: String,
    base: PathBuf,
    imports: Vec<String>,
}

/// Collect the modules that `name` needs and that `dir` has no object file for,
/// imports first. A proof is copied from its template to `dir`, where captured
/// modules already are. Other modules come from the repository. Imports found
/// in none of these belong to Lean.
fn collect(root: &Path, dir: &Path, name: &str, modules: &mut Vec<Module>) {
    let rel = name.replace('.', "/");
    if modules.iter().any(|m| m.name == name) || dir.join(format!("{rel}.olean")).is_file() {
        return;
    }
    let file = format!("{rel}.lean");
    let template = root.join(format!("tests/itree_diff/tests/xxh3/hash/{file}.in"));
    if template.is_file() {
        let copy = dir.join(&file);
        fs::create_dir_all(copy.parent().unwrap()).unwrap();
        fs::copy(template, copy).unwrap();
    }
    let base = if name.starts_with("Trusted.") {
        root.join("trusted/lean")
    } else if name.starts_with("Anneal.") {
        root.join("theory")
    } else {
        dir.to_owned()
    };
    let source = base.join(file);
    if !source.is_file() {
        assert!(base == dir, "no module {name}");
        return;
    }
    let text = fs::read_to_string(&source).unwrap();
    let imports: Vec<_> = text
        .lines()
        .filter_map(|l| l.strip_prefix("public ").unwrap_or(l).strip_prefix("import "))
        .map(str::to_owned)
        .collect();
    for import in &imports {
        collect(root, dir, import, modules);
    }
    modules.push(Module { name: name.to_owned(), base, imports });
}

/// Compile modules on up to three threads, each after its imports.
fn compile_all(modules: &[Module], compile: impl Fn(&Module) -> Result<(), String> + Sync) {
    struct State<'a> {
        waiting: Vec<&'a Module>,
        unfinished: HashSet<&'a str>,
        failure: Option<String>,
    }
    let state = Mutex::new(State {
        waiting: modules.iter().collect(),
        unfinished: modules.iter().map(|m| m.name.as_str()).collect(),
        failure: None,
    });
    let changed = Condvar::new();
    thread::scope(|scope| {
        for _ in 0..thread::available_parallelism().map_or(1, NonZero::get).min(3) {
            scope.spawn(|| {
                let mut s = state.lock().unwrap();
                while s.failure.is_none() && !s.waiting.is_empty() {
                    let ready = s
                        .waiting
                        .iter()
                        .position(|m| m.imports.iter().all(|i| !s.unfinished.contains(i.as_str())));
                    let Some(ready) = ready else {
                        s = changed.wait(s).unwrap();
                        continue;
                    };
                    let module = s.waiting.remove(ready);
                    drop(s);
                    let result = compile(module);
                    s = state.lock().unwrap();
                    s.unfinished.remove(module.name.as_str());
                    if let Err(e) = result {
                        s.failure = Some(format!("{}: {e}", module.name));
                    }
                    changed.notify_all();
                }
            });
        }
    });
    if let Some(e) = state.into_inner().unwrap().failure {
        panic!("{e}");
    }
}

fn arguments() -> (PathBuf, Mode, &'static str) {
    let mut args = env::args_os().skip(1);
    let checkout = args.next().expect("supply the pinned xxh3 checkout");
    let (mut mode, mut target) = (Mode::Stripes, X86_64);
    while let Some(flag) = args.next() {
        let new = match flag.to_str() {
            Some("--word") => Mode::Word,
            Some("--scalar") => Mode::Scalar,
            Some("--hash") => Mode::Hash,
            Some("--no-std") => {
                Mode::NoStd(match args.next().as_deref().and_then(|b| b.to_str()) {
                    Some("baseline") => Build::Baseline,
                    Some("avx2") => Build::Avx2,
                    Some("avx512f") => Build::Avx512f,
                    _ => panic!("expected baseline, avx2 or avx512f after --no-std"),
                })
            }
            Some("--target=x86_64-unknown-linux-gnu") => {
                target = X86_64;
                continue;
            }
            Some("--target=aarch64-unknown-linux-gnu") => {
                target = AARCH64;
                continue;
            }
            Some("--target=x86_64-unknown-linux-musl") => {
                target = X86_64_MUSL;
                continue;
            }
            Some("--target=aarch64-linux-android") => {
                target = ANDROID;
                continue;
            }
            Some("--target=aarch64-apple-darwin") => {
                target = APPLE_ARM64;
                continue;
            }
            Some("--target=aarch64-pc-windows-msvc") => {
                target = WINDOWS_ARM64;
                continue;
            }
            _ => panic!("unexpected argument {flag:?}"),
        };
        assert!(mode == Mode::Stripes, "{flag:?} conflicts with an earlier argument");
        mode = new;
    }
    (checkout.into(), mode, target)
}

fn main() {
    let (checkout, mode, target) = arguments();
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path().canonicalize().unwrap();
    for (name, expected) in [
        ("lib.rs", "097f81b368a72f5d4f4b30692daa3a3ac7c999b33122f72a8fe9344561735607"),
        ("xxh3.rs", "277bafe5c0f9eb1c4008161d2e60a2d018b8ad012e6d3bf2d7122c6f523cbdee"),
    ] {
        fs::write(dir.join(name), pinned(&checkout.join("src").join(name), expected)).unwrap();
    }
    let root = workspace_anneal_root().unwrap();
    let cache = resolve_default_cache_root(&root);
    let session = LeanTraceSession::prepare(&root, &cache).unwrap();
    let builds = match mode {
        Mode::NoStd(build) => vec![build],
        Mode::Hash if detects_x86_features(target) => [&[Build::Std][..], &Build::NO_STD].concat(),
        // The target enables NEON, so its one build without std selects it too.
        Mode::Hash if target == AARCH64 => vec![Build::Std, Build::Baseline],
        Mode::Hash if target == ANDROID => vec![Build::Std, Build::Baseline],
        Mode::Hash if target == APPLE_ARM64 => vec![Build::Std, Build::Baseline],
        Mode::Hash if target == WINDOWS_ARM64 => vec![Build::Std, Build::Baseline],
        _ => vec![Build::Std],
    };
    for &build in &builds {
        capture(&session, &dir, mode, build, target);
    }

    // Lean resolves a whole top-level namespace from its first matching
    // directory. Put the trace session's base and our additional modules
    // under one root, without writing into the shared cache.
    for rel in expected_base_olean_rel_paths() {
        let base = session.olean_paths.iter().find(|p| p.join(&rel).is_file()).unwrap();
        let obj = dir.join(&rel);
        fs::create_dir_all(obj.parent().unwrap()).unwrap();
        for ext in ["olean", "olean.server", "olean.private", "ir", "ir.sig"] {
            let part = base.join(&rel).with_extension(ext);
            if ext == "olean" || part.exists() {
                fs::copy(part, obj.with_extension(ext)).unwrap();
            }
        }
    }
    let path = session.lean_path_with(Some(&dir)).unwrap();
    let lean = |base: &Path, name: &str, options: &[&str], seconds: u64| {
        eprintln!("Checking {name}");
        let rel = name.replace('.', "/");
        let obj = dir.join(format!("{rel}.olean"));
        fs::create_dir_all(obj.parent().unwrap()).map_err(|e| e.to_string())?;
        let mut args: Vec<_> = options.iter().map(Into::into).collect();
        args.extend([
            "-R".into(),
            base.as_os_str().to_owned(),
            "-o".into(),
            obj.into_os_string(),
            base.join(format!("{rel}.lean")).into_os_string(),
        ]);
        let get = |k: &str| env::var_os(k);
        let inv = build_lean_invocation_with_env(&session.lean_bin, &path, &args, Some(&dir), get);
        execute(&inv, &dir, seconds)
    };
    let results = match mode {
        Mode::Hash if detects_x86_features(target) => HASH_PROOFS,
        Mode::Hash if target == ANDROID => ANDROID_PROOFS,
        Mode::Hash if target == APPLE_ARM64 => APPLE_ARM64_PROOFS,
        Mode::Hash if target == WINDOWS_ARM64 => WINDOWS_ARM64_PROOFS,
        Mode::Hash => NEON_PROOFS,
        Mode::Scalar => SCALAR_PROOFS,
        _ => &[],
    };
    if !results.is_empty() {
        let mut modules = Vec::new();
        for name in results {
            collect(&root, &dir, name, &mut modules);
            assert!(modules.iter().any(|m| m.name == *name), "no module {name}");
        }
        // Lean uses the last of several memory limits.
        compile_all(&modules, |m| lean(&m.base, &m.name, &["-M6144"], 900));
        // Name the target that the proofs read from the captures.
        fs::write(dir.join("Target.lean"), target_check(&builds, target)).unwrap();
        lean(&dir, "Target", &[], 300).unwrap_or_else(|e| panic!("{e}"));
        return;
    }

    let compile = |base: &Path, name: &str| {
        lean(base, name, &[], 300).unwrap_or_else(|e| panic!("{e}"));
    };
    compile(&dir, "Captured");
    // Extra imports beyond the standard trace session, in dependency order.
    let stripe_imports = [
        "Trusted.Framework",
        "Trusted.Framework.Link",
        "Anneal.SafeTwin.V2",
        "Anneal.MirWp.Equivalence",
        "Anneal.MirWp.V2Memory.Unaligned",
        "Anneal.MirWp.CallSafety",
        "Anneal.MirWp.ProofErgonomics",
        "Anneal.MirWp.V2ReturnMem",
        "Anneal.MirWp.V2Memory.UnalignedTransfer",
        "Anneal.XXH3",
        "Anneal.BitVec",
        "Anneal.BitVecArith",
        "Anneal.XXH3.Backend",
        "Anneal.XXH3.Secret",
        "Anneal.XXH3.Large",
        "Anneal.ListChunks",
        "Anneal.Core.BitValidity",
        "Anneal.Core.BitVecMirBridge",
        "Anneal.Simd.Layout",
        "Anneal.Simd.X86",
        "Anneal.Simd.X86Exact",
        "Anneal.XXH3.Register",
        "Anneal.XXH3.AVX2",
        "Anneal.XXH3.AVX512",
    ];
    let dispatch_imports = ["Anneal.MirWp.ProofErgonomics", "Anneal.MirWp.V2ReturnMem"];
    let word_imports = [
        "Anneal.BitVec",
        "Anneal.BitVecArith",
        "Anneal.ListChunks",
        "Anneal.Core.BitValidity",
        "Anneal.Core.BitVecMirBridge",
        "Anneal.Word",
        "Anneal.MirWp.V2ReturnMem",
        "Anneal.LoopInvV2",
        "Anneal.SccSharding.BinChunkTree",
        "Anneal.MirSymExec.V2.BinTreeLocals",
        "Anneal.MirSymExec.V2.MemLawsBytes",
        "Anneal.MirSymExec.V2.MemLawsCodec",
        "Anneal.MirSymExec.V2.MemLaws",
        "Anneal.MirSymExec.V2.Values",
        "Anneal.MirSymExec.V2.Exec.AstHelpers",
        "Anneal.MirSymExec.V2.Exec.OpsAndCoreCalls",
        "Anneal.MirSymExec.V2.Exec.Eval",
        "Anneal.MirSymExec.V2.Exec.CopyHazard",
        "Anneal.MirSymExec.V2.Exec.Step",
        "Anneal.MirSymExec.V2.Exec",
        "Anneal.MirSymExec.V2.SoundnessOperand",
        "Anneal.MirSymExec.V2.SoundnessHelpers",
        "Anneal.MirSymExec.V2.SoundnessCopyHazard",
        "Anneal.MirSymExec.V2.SoundnessStmt",
        "Anneal.MirSymExec.V2.Soundness.TermSteps",
        "Anneal.MirSymExec.V2.Soundness.CoreCalls",
        "Anneal.MirSymExec.V2.Soundness.Tree",
        "Anneal.MirSymExec.V2.Soundness.Adequacy",
        "Anneal.MirSymExec.V2.Soundness",
        "Anneal.MirSymExec.V2.AutoCuts",
        "Anneal.MirSymExec.V2",
        "Anneal.WordProof",
    ];
    let imports: &[&str] = match mode {
        Mode::NoStd(_) => &dispatch_imports,
        Mode::Word => &word_imports,
        _ => &stripe_imports,
    };
    for &name in imports {
        let source = if name.starts_with("Trusted.") { "trusted/lean" } else { "theory" };
        compile(&root.join(source), name);
    }
    let stripe_proofs = [
        "ArrayLoads",
        "StripeInputs",
        "WideMemory",
        "WideEntry",
        "WideOps",
        "StripeTransfer",
        "StripeCall",
        "WideKernels",
        "StripeBranch",
        "ScrambleBase",
        "StripeWindow",
        "ScrambleChunks",
        "ScrambleSetup",
        "ScrambleZip",
        "ScramblePoll",
        "ScrambleBody",
        "Scramble",
        "StripeIterator",
        "StripeAcc",
        "StripeCoverage",
        "StripeKernels",
        "ScalarWords",
        "ScalarLoop",
        "ScalarProof",
        "StripeEquivalent",
    ];
    let templates = root.join("tests/itree_diff/tests/xxh3");
    let proofs: &[&str] = match mode {
        Mode::NoStd(_) => &["Dispatch"],
        Mode::Word => &["Mul128"],
        _ => &stripe_proofs,
    };
    for &name in proofs {
        fs::copy(templates.join(format!("{name}.lean.in")), dir.join(format!("{name}.lean")))
            .unwrap();
        compile(&dir, name);
    }
    if let Mode::NoStd(build) = mode {
        // Name the feature that Dispatch read from the capture.
        let recorded = build.target_feature().unwrap_or("baseline");
        fs::write(
            dir.join("Recorded.lean"),
            format!(
                "import Dispatch\nexample : Captured.program.targetFeature = .{recorded} := rfl\n"
            ),
        )
        .unwrap();
        compile(&dir, "Recorded");
    }
}
