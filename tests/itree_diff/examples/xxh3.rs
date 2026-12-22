// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Replay XXH3 proofs on pinned x86-64 and AArch64 captures.
//!
//! Use an offline checkout of https://github.com/cberner/xxh3 at
//! 9a1ebc79489fdd846c5bf73cee808c26bb9219ed. From the Anneal root, run
//! `cargo run --locked -p anneal-itree-diff --example xxh3 -- /path/to/xxh3`
//! with the pinned Rust and Lean toolchains on x86_64 Linux. Append
//! `--word` after the checkout path to select only `xxh3::mul128_and_xor`
//! and prove the result against its emitted program with WordProof.
//!
//! With the pinned AArch64 standard library installed, append
//! `--scalar-targets` to compare the four scalar roots and their entire
//! callee closure on both Linux targets. Check initialization, every step,
//! and transfer of verification results for arbitrary specifications.
//!
//! Append `--no-std` to check both public dispatchers at the 240-byte
//! boundary on baseline, AVX2 and AVX-512F builds without CPU probes.
//!
//! Append `--arm` to check dispatch and the two long callers on the
//! complete AArch64 Linux std capture. The pinned target enables NEON.
//!
//! Append `--neon` to check the five AArch64 transfer and stripe helpers.
//! Use `--neon-transfers` for the three-body unit with `NeonSpec:Spec.specs`
//! and `NeonProof:Proof.verify`, including `NeonTransfer` as a proof module.
//!
//! Append `--transfers` to select just the eight x86 array transfers
//! and check the complete Profile v2 verification unit. The two Lean
//! templates provide the `TransferSpec:Spec.specs` specification and the
//! `TransferProof:Proof.verify` theorem for `cargo anneal verify rustc`.
//!
//! Only the two pinned Rust files are staged. The capture uses the std
//! feature and one module so body indices remain stable. Check the entire
//! generated Lean file before running any proofs. No external build scripts,
//! prebuilt proofs or object files from xxh3 are used.

use std::{env, fs, path::Path};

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

fn pinned(path: &Path, expected: &str) -> Vec<u8> {
    let bytes = fs::read(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    assert_eq!(format!("{:x}", Sha256::digest(&bytes)), expected, "{}", path.display());
    bytes
}

// Check both metadata and archives of the pinned target libraries.
// rustc can use a standalone metadata file or an archive.
fn check_std(sysroot: &Path, target: &str, expected: &str) {
    let dir = sysroot.join("lib/rustlib").join(target).join("lib");
    let mut digest = Sha256::new();
    for name in ["core", "alloc", "std"] {
        for ext in ["rmeta", "rlib"] {
            let prefix = format!("lib{name}-");
            let mut files =
                fs::read_dir(&dir).unwrap().map(|entry| entry.unwrap().path()).filter(|p| {
                    p.extension().is_some_and(|e| e == ext)
                        && p.file_name().unwrap().as_encoded_bytes().starts_with(prefix.as_bytes())
                });
            let path = files.next().expect("install the pinned target standard library");
            assert!(files.next().is_none(), "ambiguous {name} in {}", dir.display());
            digest.update(Sha256::digest(fs::read(path).unwrap()));
        }
    }
    assert_eq!(format!("{:x}", digest.finalize()), expected, "{target} libraries changed");
}

// Qualify declarations by the build they came from, after authenticating
// the entire generated source. The body definitions stay byte-identical.
fn named_capture(dir: &Path, out: &Path, name: &str, fingerprint: &str) {
    let source = String::from_utf8(pinned(&out.join("Captured.lean"), fingerprint)).unwrap();
    assert_eq!(source.matches("Captured").count(), 2);
    let qualified = source
        .replace("namespace Captured", &format!("namespace {name}"))
        .replace("end Captured", &format!("end {name}"));
    fs::write(dir.join(format!("{name}.lean")), qualified).unwrap();
}

fn run(inv: &Invocation, dir: &Path) {
    let out = run_supervised_with_prefix("anneal-xxh3-", inv, Some(dir), 300).unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        matches!(out.termination, Termination::Exited(s) if s.success()),
        "{}\n{stdout}{stderr}",
        out.termination.describe()
    );
    print!("{stdout}");
    eprint!("{stderr}");
}

// Follow the constant switches in the pinned no_std MIR. Check their
// folded values as well as the target requirements on both sides.
fn check_dispatch(output: &Path, feature: Option<&str>) {
    let manifest: serde_json::Value =
        serde_json::from_slice(&fs::read(output.join("capture.json")).unwrap()).unwrap();
    assert_eq!(manifest["configuration"]["target_feature"], serde_json::json!(feature));
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    assert_eq!(bodies.len(), 52);
    for (entry, width) in [(1, 64), (2, 128)] {
        let body = &bodies[entry];
        assert_eq!(body["identity"], format!("rust-path-v1::xxh3::hash{width}_with_seed"));
        assert_eq!(body["target_feature"], serde_json::json!(feature));
        let blocks = &body["blocks"];
        let branch = |index: usize, condition: bool| {
            let term = &blocks[index]["terminator"];
            assert_eq!(term["kind"], "switch_int");
            assert_eq!(term["targets"][0][0], "0");
            let dest = if condition { &term["otherwise"] } else { &term["targets"][0][1] };
            dest.as_u64().unwrap() as usize
        };
        let assignment = |index: usize| {
            &blocks[index]["statements"].as_array().unwrap().last().unwrap()["value"]
        };
        let test = assignment(1);
        assert_eq!(test["op"], "le");
        let limit = test["right"]["lit"]["bits"].as_str().unwrap().parse::<usize>().unwrap();
        for n in [240, 241] {
            let mut block = branch(1, n <= limit);
            for guard in [4, 7] {
                if block == guard {
                    let value = &assignment(block)["operand"]["lit"]["bits"];
                    assert!(value == "0" || value == "1");
                    block = branch(block, value == "1");
                }
            }
            let term = &blocks[block]["terminator"];
            assert_eq!(term["kind"], "call");
            let callee = &bodies[term["callee"].as_u64().unwrap() as usize];
            let suffix = if n == 240 {
                "0to240"
            } else {
                match feature {
                    Some("avx512f") => "large_avx512",
                    Some("avx2") => "large_avx2",
                    _ => "large_generic",
                }
            };
            assert_eq!(callee["identity"], format!("rust-path-v1::xxh3::hash{width}_{suffix}"));
            assert_eq!(callee["target_feature"], serde_json::json!(feature));
        }
    }
}

fn main() {
    let mut args = env::args_os().skip(1);
    let checkout = args.next().expect("supply the pinned xxh3 checkout");
    let flag = args.next();
    let word = flag.as_deref() == Some(std::ffi::OsStr::new("--word"));
    let scalar_targets = flag.as_deref() == Some(std::ffi::OsStr::new("--scalar-targets"));
    let no_std = flag.as_deref() == Some(std::ffi::OsStr::new("--no-std"));
    let transfers = flag.as_deref() == Some(std::ffi::OsStr::new("--transfers"));
    let arm = flag.as_deref() == Some(std::ffi::OsStr::new("--arm"));
    let neon_transfers = flag.as_deref() == Some(std::ffi::OsStr::new("--neon-transfers"));
    let neon = flag.as_deref() == Some(std::ffi::OsStr::new("--neon"));
    assert!(
        flag.is_none()
            || word
            || scalar_targets
            || no_std
            || transfers
            || neon
            || neon_transfers
            || arm,
        "unknown mode"
    );
    assert!(args.next().is_none(), "unexpected extra arguments");
    let src = Path::new(&checkout).join("src");
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path().canonicalize().unwrap();
    let lib = dir.join("lib.rs");
    let module = dir.join("xxh3.rs");
    fs::write(
        &lib,
        pinned(
            &src.join("lib.rs"),
            "097f81b368a72f5d4f4b30692daa3a3ac7c999b33122f72a8fe9344561735607",
        ),
    )
    .unwrap();
    fs::write(
        &module,
        pinned(
            &src.join("xxh3.rs"),
            "277bafe5c0f9eb1c4008161d2e60a2d018b8ad012e6d3bf2d7122c6f523cbdee",
        ),
    )
    .unwrap();
    let root = workspace_anneal_root().unwrap();
    let cache = resolve_default_cache_root(&root);
    let session = LeanTraceSession::prepare(&root, &cache).unwrap();
    let capture = dir.join("capture");
    let invoke = |target: &str, output: &Path| {
        build_capture_invocation_with_env(
            &session.capture_bin,
            &lib,
            "xxh3",
            target,
            output,
            &session.rust_sysroot,
            &session.dylib_search_path,
            &session.child_path,
            &[],
            Some(&dir),
            |k| env::var_os(k),
        )
        .arg("--source-file")
        .arg(&module)
    };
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
    let compile = |base: &Path, name: &str| {
        eprintln!("Checking {name}");
        let rel = name.replace('.', "/");
        let obj = dir.join(format!("{rel}.olean"));
        fs::create_dir_all(obj.parent().unwrap()).unwrap();
        let args = [
            "-R".into(),
            base.as_os_str().to_owned(),
            "-o".into(),
            obj.into_os_string(),
            base.join(format!("{rel}.lean")).into_os_string(),
        ];
        let inv =
            build_lean_invocation_with_env(&session.lean_bin, &path, &args, Some(&dir), |k| {
                env::var_os(k)
            });
        run(&inv, &dir);
    };
    let templates = root.join("tests/itree_diff/tests/xxh3");
    let proof = |name: &str| {
        fs::copy(templates.join(format!("{name}.lean.in")), dir.join(format!("{name}.lean")))
            .unwrap();
        compile(&dir, name);
    };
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
        "Anneal.XXH3.Neon",
        "Anneal.ListChunks",
        "Anneal.Core.BitValidity",
        "Anneal.Core.BitVecMirBridge",
        "Anneal.Simd.Layout",
        "Anneal.Simd.X86",
        "Anneal.Simd.X86Exact",
        "Anneal.XXH3.Register",
        "Anneal.XXH3.AVX2",
        "Anneal.XXH3.AVX512",
        "Anneal.XXH3.Dispatch",
    ];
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
    let imports: &[&str] = if word { &word_imports } else { &stripe_imports };
    let compile_imports = || {
        for &name in imports {
            let source = if name.starts_with("Trusted.") { "trusted/lean" } else { "theory" };
            compile(&root.join(source), name);
        }
    };
    if no_std {
        for (feature, name, fingerprint) in [
            (None, "Baseline", "fbf996c8ec6d4cfb3403b9f0b8ba867458fb5dc22ee55a241f10d03f0c0735ff"),
            (
                Some("avx2"),
                "Avx2",
                "af6fece9c3d3dd15e2af6ee9cc331beb49bbe2f55ef0e0edf277838d67058e00",
            ),
            (
                Some("avx512f"),
                "Avx512",
                "157504a9a4c23556b2ace4e08c3581736396820e822eb33b077cf4f842fb87a0",
            ),
        ] {
            let out = dir.join(feature.unwrap_or("baseline"));
            let mut request = invoke("x86_64-unknown-linux-gnu", &out)
                .arg("--scope")
                .arg("crate")
                .arg("--shard-min-bodies")
                .arg("52");
            if let Some(name) = feature {
                request = request.arg("--target-feature").arg(name);
            }
            run(&request, &dir);
            check_dispatch(&out, feature);
            named_capture(&dir, &out, name, fingerprint);
            compile(&dir, name);
        }
        compile_imports();
        proof("DispatchSteps");
        proof("DispatchEntry");
        proof("BuildDispatch");
        proof("BuildCall");
        proof("BuildReturn");
        return;
    }
    let invoke =
        |target: &str, output: &Path| invoke(target, output).arg("--cfg").arg("feature=\"std\"");
    const ARM_STD: &str = "507a4439b2995cee7e09dd4aa3fbb82040374c925e5897a9635afc499f7f24e4";
    if arm {
        let target = "aarch64-unknown-linux-gnu";
        check_std(&session.rust_sysroot, target, ARM_STD);
        let request = invoke(target, &capture)
            .arg("--scope")
            .arg("crate")
            .arg("--shard-min-bodies")
            .arg("52");
        run(&request, &dir);
        let manifest: serde_json::Value =
            serde_json::from_slice(&fs::read(capture.join("capture.json")).unwrap()).unwrap();
        assert_eq!(manifest["configuration"]["target"], target);
        assert_eq!(manifest["program"]["bodies"].as_array().unwrap().len(), 41);
        let fingerprint = "4e681a4c686602542085b26ea5b3ba94bbd59056bc663b8366beb33ea5a1d734";
        fs::write(dir.join("Captured.lean"), pinned(&capture.join("Captured.lean"), fingerprint))
            .unwrap();
        compile(&dir, "Captured");
        compile_imports();
        proof("DispatchSteps");
        proof("DispatchEntry");
        proof("ArmDispatch");
        proof("ArmCalls");
        return;
    }
    if neon || neon_transfers {
        let target = "aarch64-unknown-linux-gnu";
        check_std(&session.rust_sysroot, target, ARM_STD);
        let mut request = invoke(target, &capture);
        for op in ["load_bytes", "load_u64s", "store_u64s"] {
            request = request.arg("--select").arg(format!("xxh3::{op}_neon"));
        }
        if neon {
            for op in ["scramble_accumulators", "accumulate_stripe"] {
                request = request.arg("--select").arg(format!("xxh3::{op}_neon"));
            }
        }
        run(&request, &dir);
        let manifest: serde_json::Value =
            serde_json::from_slice(&fs::read(capture.join("capture.json")).unwrap()).unwrap();
        assert_eq!(manifest["configuration"]["target"], target);
        let fingerprint = if neon {
            "b1944a33b48ce2ca37c39d74231c46ee0d350b254e4660e2bc31aae086ef0eb4"
        } else {
            "f9e4f32da12528ada86d109cc87b46f7289b80c5a50bd839d91278375cec329a"
        };
        fs::write(dir.join("Captured.lean"), pinned(&capture.join("Captured.lean"), fingerprint))
            .unwrap();
        compile(&dir, "Captured");
        compile_imports();
        proof("NeonTransfer");
        if neon {
            proof("NeonAdmission");
            proof("NeonReinterpret");
            proof("NeonOps");
            proof("NeonProducts");
            proof("NeonKeys");
            proof("NeonAcc");
        } else {
            proof("NeonSpec");
            proof("NeonProof");
        }
        return;
    }
    if scalar_targets {
        let fingerprint = "c9ccdc8ed51a0bf46954e8d85f4e123096f1c25ec3e7ec8fd0cd8b57a3a1ccf1";
        for (target, name, std_digest) in [
            (
                "x86_64-unknown-linux-gnu",
                "X86Scalar",
                "208b0f8dc71a95d2c3bb9feb068aa174bf78a9dddab49a5d655373090224177e",
            ),
            ("aarch64-unknown-linux-gnu", "Aarch64Scalar", ARM_STD),
        ] {
            check_std(&session.rust_sysroot, target, std_digest);
            let output = dir.join(target);
            let mut request = invoke(target, &output).arg("--shard-min-bodies").arg("52");
            for root in [
                "xxh3::hash64_0to240",
                "xxh3::hash128_0to240",
                "xxh3::hash64_large_generic",
                "xxh3::hash128_large_generic",
            ] {
                request = request.arg("--select").arg(root);
            }
            run(&request, &dir);
            let manifest: serde_json::Value =
                serde_json::from_slice(&fs::read(output.join("capture.json")).unwrap()).unwrap();
            assert_eq!(manifest["configuration"]["target"], target);
            assert_eq!(manifest["program"]["bodies"].as_array().unwrap().len(), 32);
            assert_eq!(manifest["configuration"]["pointer_bits"], 64);
            assert_eq!(manifest["configuration"]["endian"], "little");
            named_capture(&dir, &output, name, fingerprint);
            compile(&dir, name);
        }
        let proof = root.join("tests/itree_diff/tests/xxh3/ScalarTargets.lean.in");
        fs::copy(proof, dir.join("ScalarTargets.lean")).unwrap();
        compile(&dir, "ScalarTargets");
        return;
    }
    let inv = invoke("x86_64-unknown-linux-gnu", &capture);
    let (inv, fingerprint) = if transfers {
        let mut request = inv;
        for backend in ["avx2", "avx512"] {
            for op in ["load_bytes", "store_bytes", "load_u64s", "store_u64s"] {
                request = request.arg("--select").arg(format!("xxh3::{op}_{backend}"));
            }
        }
        (request, "037c96fc6ab19cc5aa588d59a2f23948bed377baaddbc8260d2a3eac24ca1d7b")
    } else if word {
        (
            inv.arg("--select").arg("xxh3::mul128_and_xor"),
            "0649a03d3b01cfa96b371ae692b35e0d9b63911eeac5996d14022c30943c543d",
        )
    } else {
        (
            inv.arg("--scope").arg("crate").arg("--shard-min-bodies").arg("52"),
            "2008db9358d4bab259b8e37a9b076aaba0073658cdf2f8fa60af47240a6aeeae",
        )
    };
    run(&inv, &dir);
    fs::write(dir.join("Captured.lean"), pinned(&capture.join("Captured.lean"), fingerprint))
        .unwrap();

    compile(&dir, "Captured");
    compile_imports();
    if transfers {
        proof("TransferSpec");
        proof("TransferProof");
        return;
    }
    let stripe_proofs = [
        "CallerBounds",
        "ArrayLoads",
        "LargeCalls",
        "DispatchGuards",
        "DispatchSteps",
        "DispatchEntry",
        "RuntimeDispatch",
        "NeonMemory",
        "NeonPair",
        "StripeInputs",
        "WideMemory",
        "WideEntry",
        "WideOps",
        "SecretAdd",
        "SecretSetup",
        "SecretBlocks",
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
        "ScalarWords",
        "ScalarBranches",
        "ScalarCallSites",
        "ScalarPush",
        "Empty",
        "EmptyKey",
        "EmptyMath",
        "EmptyHalves",
        "EmptyCombine",
        "EmptyPair",
        "EmptyPublic",
        "EmptyPublicWide",
        "TinyOps",
        "TinyBytes",
        "TinyLast",
        "TinyFetch",
        "TinyPack",
        "TinyMath",
        "TinyEntry",
        "TinyFinish",
        "TinyLow",
        "Tiny64",
        "TinyRot",
        "TinySpin",
        "TinyWide",
        "TinyUpper",
        "Tiny128",
        "ScalarLoop",
        "ScalarProof",
        "ScrambleScalarLoop",
        "ScalarScramble",
        "StripeCoverage",
        "StripeSchedule",
        "StripeKernels",
        "StripeEquivalent",
    ];
    let proofs: &[&str] = if word { &["Mul128"] } else { &stripe_proofs };
    for &name in proofs {
        proof(name);
    }
}
