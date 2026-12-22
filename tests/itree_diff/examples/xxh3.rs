// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Check XXH3 array transfers, stripes and captured hash paths. The
//! empty-input proofs run both public entry points with arbitrary seeds.
//!
//! Use an offline checkout of https://github.com/cberner/xxh3 at
//! 9a1ebc79489fdd846c5bf73cee808c26bb9219ed. From the Anneal root, run
//! `cargo run --locked -p anneal-itree-diff --example xxh3 -- /path/to/xxh3`
//! with the pinned Rust and Lean toolchains on x86_64 Linux. Append
//! `--word` after the checkout path to select only `xxh3::mul128_and_xor`
//! and prove the result against its emitted program with WordProof.
//! Use `--cross-scalar` with the matching AArch64 GNU/Linux rust-std
//! component to prove identical scalar behavior on both targets. Install
//! rust-std with rustup target add --toolchain nightly-2026-05-31
//! aarch64-unknown-linux-gnu. Reference correctness is a separate theorem.
//!
//! Use `--neon` with that same target library to verify both captured
//! NEON kernels, including the helper calls and the complete loop, and
//! both public dispatch paths. Use `--neon-no-std` to check the compiled
//! AArch64 dispatch without the standard library.
//!
//! Use `--no-std baseline`, `--no-std +avx2` or `--no-std +avx512f` to
//! check compile-time dispatch for both widths at the 240-byte boundary.
//!
//! Only the two pinned Rust files are staged. The default uses the std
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

// Pin the target library files from the 2026-05-31 nightly archive
// rust-std-nightly-aarch64-unknown-linux-gnu.tar.xz, SHA-256
// 44808b777a7e217776d825e884a0876ab531b90fd1aef5f2db28f45daf923ae3.
// Hash each filename and content digest in sorted order so the check
// works with both rustup and manually unpacked sysroots.
fn check_arm_std(sysroot: &Path) {
    let lib = sysroot.join("lib/rustlib/aarch64-unknown-linux-gnu/lib");
    let mut files: Vec<_> = fs::read_dir(lib)
        .expect("install the pinned AArch64 rust-std component")
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.is_file())
        .collect();
    files.sort();
    let mut hash = Sha256::new();
    for path in files {
        hash.update(path.file_name().unwrap().as_encoded_bytes());
        hash.update([0]);
        hash.update(Sha256::digest(fs::read(path).unwrap()));
    }
    assert_eq!(
        format!("{:x}", hash.finalize()),
        "76b9ae2e7de9a4c6c101d77498877e5525235e8879e892f36b719ee51f42d368",
        "AArch64 rust-std differs from the pinned nightly"
    );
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

fn main() {
    let mut args = env::args_os().skip(1);
    let checkout = args.next().expect("supply the pinned xxh3 checkout");
    let mut profile = None;
    let mode = args.next();
    let neon_no_std = mode.as_deref().is_some_and(|s| s == "--neon-no-std");
    let neon = neon_no_std || mode.as_deref().is_some_and(|s| s == "--neon");
    let (word, cross) = match mode {
        None => (false, false),
        Some(_) if neon => (false, false),
        Some(flag) if flag == "--word" => (true, false),
        Some(flag) if flag == "--cross-scalar" => (false, true),
        Some(flag) if flag == "--no-std" => {
            let feature = args.next().expect("supply a build profile");
            profile = Some(match feature.to_str() {
                Some("baseline") => (
                    "baseline",
                    "baseline",
                    "generic",
                    "12",
                    "fbf996c8ec6d4cfb3403b9f0b8ba867458fb5dc22ee55a241f10d03f0c0735ff",
                ),
                Some("+avx2") => (
                    "+avx2",
                    "avx2",
                    "avx2",
                    "12",
                    "af6fece9c3d3dd15e2af6ee9cc331beb49bbe2f55ef0e0edf277838d67058e00",
                ),
                Some("+avx512f") => (
                    "+avx512f",
                    "avx512f",
                    "avx512",
                    "6",
                    "157504a9a4c23556b2ace4e08c3581736396820e822eb33b077cf4f842fb87a0",
                ),
                _ => panic!("expected baseline, +avx2 or +avx512f"),
            });
            (false, false)
        }
        Some(_) => panic!("expected --word, --cross-scalar, --neon, --neon-no-std or --no-std"),
    };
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
    let invocation = |target: &str, output: &Path| {
        let inv = build_capture_invocation_with_env(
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
        .arg(&module);
        match profile {
            Some((flag, ..)) => inv.arg(format!("--target-feature={flag}")),
            None if neon_no_std => inv,
            None => inv.arg("--cfg").arg("feature=\"std\""),
        }
    };
    let x86 = "x86_64-unknown-linux-gnu";
    let arm = "aarch64-unknown-linux-gnu";
    if cross || neon {
        check_arm_std(&session.rust_sysroot);
    }
    if cross {
        for (target, name) in [(x86, "X86Scalar"), (arm, "ArmScalar")] {
            let output = dir.join(target);
            let inv = invocation(target, &output)
                .arg("--select=xxh3::hash64_0to240")
                .arg("--select=xxh3::hash128_0to240")
                .arg("--select=xxh3::hash64_large_generic")
                .arg("--select=xxh3::hash128_large_generic")
                .arg("--shard-min-bodies=52");
            run(&inv, &dir);
            let manifest: serde_json::Value =
                serde_json::from_slice(&fs::read(output.join("capture.json")).unwrap()).unwrap();
            assert_eq!(manifest["configuration"]["target"], target);
            let source = pinned(
                &output.join("Captured.lean"),
                "c9ccdc8ed51a0bf46954e8d85f4e123096f1c25ec3e7ec8fd0cd8b57a3a1ccf1",
            );
            // Keep the two programs separate. Only rename the enclosing
            // namespace after checking the digest of the entire module.
            let source = String::from_utf8(source).unwrap();
            assert_eq!(source.matches("Captured").count(), 2);
            let renamed = source
                .replace("namespace Captured", &format!("namespace {name}"))
                .replace("end Captured", &format!("end {name}"));
            fs::write(dir.join(format!("{name}.lean")), renamed).unwrap();
        }
    } else {
        let target = if neon { arm } else { x86 };
        let inv = invocation(target, &capture);
        let (inv, fingerprint) = if word {
            (
                inv.arg("--select").arg("xxh3::mul128_and_xor"),
                "0649a03d3b01cfa96b371ae692b35e0d9b63911eeac5996d14022c30943c543d",
            )
        } else {
            (
                inv.arg("--scope").arg("crate").arg("--shard-min-bodies").arg("52"),
                if neon_no_std {
                    "61e596b140315e58eeafd60cef8c05f8ec032a63c963ee131afd21d36e8d1b17"
                } else if neon {
                    "549536dde62e9169271952db6532dd7d1be00dc14976b41d3932ca21a526c1d6"
                } else {
                    profile.map(|p| p.4).unwrap_or(
                        "2008db9358d4bab259b8e37a9b076aaba0073658cdf2f8fa60af47240a6aeeae",
                    )
                },
            )
        };
        run(&inv, &dir);
        if neon {
            let manifest: serde_json::Value =
                serde_json::from_slice(&fs::read(capture.join("capture.json")).unwrap()).unwrap();
            assert_eq!(manifest["configuration"]["target"], arm);
        }
        fs::write(dir.join("Captured.lean"), pinned(&capture.join("Captured.lean"), fingerprint))
            .unwrap();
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
    if cross {
        compile(&dir, "X86Scalar");
        compile(&dir, "ArmScalar");
        fs::write(dir.join("CrossScalar.lean"), include_str!("../tests/xxh3/CrossScalar.lean.in"))
            .unwrap();
        compile(&dir, "CrossScalar");
        return;
    }
    compile(&dir, "Captured");
    if let Some((_, requirement, backend, steps, _)) = profile {
        for name in ["Anneal.MirWp.V2ReturnMem", "Anneal.XXH3"] {
            compile(&root.join("theory"), name);
        }
        for name in ["DispatchInputs", "DispatchCore"] {
            fs::copy(
                root.join(format!("tests/itree_diff/tests/xxh3/{name}.lean.in")),
                dir.join(format!("{name}.lean")),
            )
            .unwrap();
            compile(&dir, name);
        }
        let proof = include_str!("../tests/xxh3/BuildDispatch.lean.in")
            .replace("@REQ@", requirement)
            .replace("@NAME@", backend)
            .replace("@STEPS@", steps);
        fs::write(dir.join("BuildDispatch.lean"), proof).unwrap();
        compile(&dir, "BuildDispatch");
        return;
    }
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
        "Anneal.XXH3.Neon",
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
    for &name in imports {
        let source = if name.starts_with("Trusted.") { "trusted/lean" } else { "theory" };
        compile(&root.join(source), name);
    }
    let stripe_proofs = [
        "ArrayLoads",
        "NeonPair",
        "StripeInputs",
        "WideMemory",
        "WideEntry",
        "StripeShared",
        "WideOps",
        "StripeTransfer",
        "StripeCall",
        "WideKernels",
        "StripeWide",
        "StripeBranch",
        "ScrambleCommon",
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
        "ScalarBounds",
        "ScalarWords",
        "SecretWindow",
        "DispatchInputs",
        "DispatchCore",
        "DispatchRun",
        "ScalarLoop",
        "GenSecretBase",
        "GenSecretSetup",
        "GenSecretLoop",
        "GenSecretSteps",
        "GenSecret",
        "GenSecretGenericBase",
        "GenSecretGenericWord",
        "GenSecretGeneric",
        "Empty64",
        "EmptyEntry",
        "Empty128",
        "TinyBytes",
        "Tiny64",
        "ScalarScramble",
        "GenericScramble",
        "GenericScrambleEquivalent",
        "ScalarProof",
        "StripeEquivalent",
    ];
    let neon_proofs = [
        "DispatchInputs",
        "ArmDispatch",
        "NeonPair",
        "StripeInputs",
        "WideMemory",
        "WideEntry",
        "StripeShared",
        "StripeTransfer",
        "StripeCall",
        "StripeBranch",
        "NeonCodec",
        "NeonBase",
        "NeonTransfer",
        "NeonWindow",
        "NeonChunks",
        "NeonSetup",
        "NeonZip",
        "NeonPoll",
        "NeonIterator",
        "NeonAcc",
        "NeonScramble",
        "ScrambleCommon",
        "ScalarWords",
        "ScalarLoop",
        "ScalarScramble",
        "GenericScramble",
        "ScalarProof",
        "NeonKernels",
    ];
    let templates = root.join("tests/itree_diff/tests/xxh3");
    let proofs: &[&str] = if word {
        &["Mul128"]
    } else if neon_no_std {
        &["DispatchInputs", "ArmDispatch"]
    } else if neon {
        &neon_proofs
    } else {
        &stripe_proofs
    };
    if !word && !neon_no_std {
        let (stripe, scramble, shift) = if neon { ("20", "12", "13") } else { ("29", "18", "19") };
        let bindings = include_str!("../tests/xxh3/ScalarBindings.lean.in")
            .replace("@STRIPE@", stripe)
            .replace("@SCRAMBLE@", scramble)
            .replace("@SHIFT@", shift);
        fs::write(dir.join("ScalarBindings.lean"), bindings).unwrap();
        compile(&dir, "ScalarBindings");
    }
    for &name in proofs {
        fs::copy(templates.join(format!("{name}.lean.in")), dir.join(format!("{name}.lean")))
            .unwrap();
        compile(&dir, name);
    }
}
