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
//!   functions of the whole crate on every valid query. `HASH_PROOFS` lists
//!   the ones that state results. It also captures the three builds of
//!   `--no-std` and proves their results.
//! - `--no-std` and one of `baseline`, `avx2` and `avx512f` captures the crate
//!   without the std feature, built with that x86 target feature. There the
//!   choice of the backend is made at compile time. The proof runs the two
//!   seeded hash functions up to the call that the build selects, for all
//!   inputs, and checks that the recorded feature covers it.
//!
//! The proofs of `--hash` take about half an hour of processor time, on up
//! to three cores, and up to 4 GB of memory for one module. The limits of this
//! mode are therefore higher than those of the others.
//!
//! Only the two pinned Rust files are staged. Only the three builds of
//! `--no-std` lack the std feature. Every capture has one module so body
//! indices remain stable. Check the entire generated Lean file before running
//! any proofs. No external build scripts, prebuilt proofs or object files from
//! xxh3 are used.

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

/// The modules under `tests/xxh3/hash` that state results of `--hash`.
const HASH_PROOFS: &[&str] = &[
    "Result.ScalarTotal",
    "Result.Reference",
    "Result.Windows",
    "Result.Avx2",
    "Result.Avx512",
    "Result.NoStd",
];

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Stripes,
    Word,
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
fn fingerprint(mode: Mode, build: Build) -> &'static str {
    match (mode, build) {
        (Mode::Word, _) => "0649a03d3b01cfa96b371ae692b35e0d9b63911eeac5996d14022c30943c543d",
        (_, Build::Std) => "2008db9358d4bab259b8e37a9b076aaba0073658cdf2f8fa60af47240a6aeeae",
        (_, Build::Baseline) => "fbf996c8ec6d4cfb3403b9f0b8ba867458fb5dc22ee55a241f10d03f0c0735ff",
        (_, Build::Avx2) => "b751fc85dc13dfa5406496ecf98cb2ada969b5eb7a3c5a4a4007cf3f389164fd",
        (_, Build::Avx512f) => "84ba5d2d4adf8c8c3fa0b31a38b1b423a3113af7eb117eacaa999919de294b92",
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

/// Capture the crate at `lib` and write the result as a module of `dir`.
fn capture(session: &LeanTraceSession, dir: &Path, mode: Mode, build: Build) {
    let out = dir.join(format!("capture-{}", build.module()));
    let mut inv = build_capture_invocation_with_env(
        &session.capture_bin,
        &dir.join("lib.rs"),
        "xxh3",
        X86_64,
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
    let inv = if mode == Mode::Word {
        inv.arg("--select").arg("xxh3::mul128_and_xor")
    } else {
        inv.arg("--scope").arg("crate")
    };
    run(&inv.arg("--shard-min-bodies").arg("52"), dir);

    let record = fs::read(out.join("capture.json")).unwrap();
    let record: serde_json::Value = serde_json::from_slice(&record).unwrap();
    for part in ["configuration", "program"] {
        assert_eq!(record[part]["target_feature"].as_str(), build.target_feature(), "{part}");
    }
    let lean = pinned(&out.join("Captured.lean"), fingerprint(mode, build));
    let mut lean = String::from_utf8(lean).unwrap();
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

fn arguments() -> (PathBuf, Mode) {
    let mut args = env::args_os().skip(1);
    let checkout = args.next().expect("supply the pinned xxh3 checkout");
    let mut mode = Mode::Stripes;
    while let Some(flag) = args.next() {
        let new = match flag.to_str() {
            Some("--word") => Mode::Word,
            Some("--hash") => Mode::Hash,
            Some("--no-std") => {
                Mode::NoStd(match args.next().as_deref().and_then(|b| b.to_str()) {
                    Some("baseline") => Build::Baseline,
                    Some("avx2") => Build::Avx2,
                    Some("avx512f") => Build::Avx512f,
                    _ => panic!("expected baseline, avx2 or avx512f after --no-std"),
                })
            }
            _ => panic!("unexpected argument {flag:?}"),
        };
        assert!(mode == Mode::Stripes, "{flag:?} conflicts with an earlier argument");
        mode = new;
    }
    (checkout.into(), mode)
}

fn main() {
    let (checkout, mode) = arguments();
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
        Mode::Hash => [&[Build::Std][..], &Build::NO_STD].concat(),
        _ => vec![Build::Std],
    };
    for build in builds {
        capture(&session, &dir, mode, build);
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
    if mode == Mode::Hash {
        let mut modules = Vec::new();
        for name in HASH_PROOFS {
            collect(&root, &dir, name, &mut modules);
            assert!(modules.iter().any(|m| m.name == *name), "no module {name}");
        }
        // Lean uses the last of several memory limits.
        compile_all(&modules, |m| lean(&m.base, &m.name, &["-M6144"], 900));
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
