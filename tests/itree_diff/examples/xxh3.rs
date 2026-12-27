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
//! 7530c4f95fa2012e895fc57050ef8b84c52f3716. From the Anneal root, run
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
//!   results.
//! - `--scalar` selects the 32 functions of `SCALAR`, which use no vector
//!   registers, and checks the modules of `SCALAR_PROOFS`, from the same
//!   directory.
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
//! The proofs of `--hash` for x86_64 take up to two hours of processor time.
//! Those of `--scalar` and of `--hash` for aarch64 take about half an hour.
//! They run on up to three cores and need up to 9 GiB of memory for one
//! module.
//! The limits of these modes are therefore higher than those of the others.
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
const AARCH64: &str = "aarch64-unknown-linux-gnu";

/// The scalar hash paths that take a seed, and the helpers they call, in
/// source order. None of them detects a CPU feature or uses a vector
/// intrinsic.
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

/// The modules under `tests/xxh3/hash` that state results of `--hash` for
/// x86_64.
const HASH_PROOFS: &[&str] = &[
    "Result.ScalarTotal",
    "Result.Reference",
    "Result.Windows",
    "Result.Avx2",
    "Result.Avx512",
    "Result.NoStd",
    "Result.Public",
    "Result.Dispatch",
    "Result.Unseeded",
    "Result.NoStdUnseeded",
];

/// Those for aarch64.
const NEON_PROOFS: &[&str] = &[
    "Result.NeonWindows",
    "Result.Neon",
    "Result.NeonPublic",
    "Result.NeonDispatch",
    "Result.NeonUnseeded",
];

/// Those that need only the functions in `SCALAR`, for either target.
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
            "eeadd7296c8bcb663db24375a5029abdcf007da03e35bfc5a81eaaf83fdceecb"
        }
        (Mode::Scalar, _, AARCH64) => {
            "1bf221be414cee714e559e0b3a4840af710c46bf0db11416149609c019970e58"
        }
        (_, Build::Std, X86_64) => {
            "3baab3e5920864d7c9a72649a92e80fa1e0f9b5f0c355b7fdbab91e8961e9046"
        }
        (_, Build::Baseline, X86_64) => {
            "7a65ccd99a93fca48e3162755f45c52da9756d846928f909df83389266b628bd"
        }
        (_, Build::Avx2, X86_64) => {
            "37145cce3a5c6f3764fe6f9d4a588d44cd5ffe3659b88f69f8546c812d831ee2"
        }
        (_, Build::Avx512f, X86_64) => {
            "2027d5987d0172534fbf296c4fc01979140eac23606719ec07ab96bcb0b04afb"
        }
        (Mode::Hash, Build::Std, AARCH64) => {
            "b7cdfe9799e4adab4fedbc77cde61914478ba1e24c2756222ca043531921c920"
        }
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

/// Check that the capture for the other target is the same file except for
/// the target it names. With `execution_ignores_target` in
/// `theory/Anneal/MirSymExec/V2/Canaries/X86.lean`, the captured functions
/// then have the same results on both.
fn check_only_target_differs(mode: Mode, target: &str, captured: &str) {
    let mut constructors = [(X86_64, "x86_64UnknownLinuxGnu"), (AARCH64, "aarch64UnknownLinuxGnu")];
    if target != X86_64 {
        constructors.reverse();
    }
    let [(_, own), (other_target, other)] = constructors;
    assert_eq!(captured.matches(own).count(), 1);
    assert_eq!(
        format!("{:x}", Sha256::digest(captured.replace(own, other))),
        fingerprint(mode, Build::Std, other_target)
    );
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
    run(&inv.arg("--shard-min-bodies").arg("81"), dir);

    let record = fs::read(out.join("capture.json")).unwrap();
    let record: serde_json::Value = serde_json::from_slice(&record).unwrap();
    for part in ["configuration", "program"] {
        assert_eq!(record[part]["target_feature"].as_str(), build.target_feature(), "{part}");
    }
    let lean = pinned(&out.join("Captured.lean"), fingerprint(mode, build, target));
    let mut lean = String::from_utf8(lean).unwrap();
    if matches!(mode, Mode::Word | Mode::Scalar) {
        check_only_target_differs(mode, target, &lean);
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
        ("lib.rs", "cc0f918b26e9a2470edad53c5aa1f033631a54114e2ed6293c9760b4f5d5d461"),
        ("xxh3.rs", "7e622d3fc3332c67bd4d684733ca00ba567f80cc4099b1582be920e9f38bdd32"),
    ] {
        fs::write(dir.join(name), pinned(&checkout.join("src").join(name), expected)).unwrap();
    }
    let root = workspace_anneal_root().unwrap();
    let cache = resolve_default_cache_root(&root);
    let session = LeanTraceSession::prepare(&root, &cache).unwrap();
    let builds = match mode {
        Mode::NoStd(build) => vec![build],
        Mode::Hash if target == X86_64 => [&[Build::Std][..], &Build::NO_STD].concat(),
        _ => vec![Build::Std],
    };
    for build in builds {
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
        Mode::Hash if target == X86_64 => HASH_PROOFS,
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
        // Lean uses the last of several memory limits. The seeded 128-bit
        // functions that hold two bodies need more than 8 GiB for inputs
        // of more than one block.
        compile_all(&modules, |m| lean(&m.base, &m.name, &["-M9216"], 900));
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
