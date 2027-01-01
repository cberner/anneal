// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! End-to-end checks of explicit instantiation and required constants,
//! onboarding hints, long identity bodies, and the Profile v2 lint.

use super::*;

mod long_identity_bodies;
mod profile_v2_lint;

#[test]
fn explicit_instantiation_and_required_consts_verify_end_to_end() {
    let staged = new_workspace("anneal-mono-consts-").stage().unwrap();
    let work = staged.work_dir();
    let mut req = write_scalar_baseline(work);

    fs::write(
        work.join("rust/lib.rs"),
        "pub trait LayoutVal: Sized {\n\
             const VAL: usize = {\n\
                 assert!(core::mem::size_of::<Self>() > 0);\n\
                 core::mem::size_of::<Self>()\n\
             };\n\
         }\n\
         impl LayoutVal for u64 {}\n\
         impl LayoutVal for () {}\n\
         pub fn layout_val<T: LayoutVal>() -> usize {\n\
             const { assert!(core::mem::size_of::<T>() > 0); }\n\
             T::VAL\n\
         }\n",
    )
    .unwrap();
    fs::write(
        work.join("lean/Spec.lean"),
        lean_source(
            "import Trusted.MirSemantics",
            "namespace Spec\n\
             open Trusted.MirAst Trusted.MirSemantics\n\
             def expectedReturn : TerminalOut :=\n  \
               .returned ⟨.scalar ⟨.isize, false, BitVec.ofNat 128 8⟩, ⟨[]⟩⟩\n\
             noncomputable def returnsEight (program : Program) : Prop :=\n  \
               let entry := entryProgForBody program 0\n  \
               let call : Query := { args := [] }\n  \
               SatisfiesPost entry call (fun outcome => outcome = expectedReturn) ∧\n    \
                 (¬ Diverges entry call) ∧ Behavior entry call expectedReturn\n\
             noncomputable def specs : Specs := ⟨fun _ _ => True, returnsEight⟩\n\
             end Spec",
        ),
    )
    .unwrap();
    fs::write(
        work.join("lean/Proof.lean"),
        lean_source(
            "import Expected\nimport Anneal.MirWp",
            "namespace Proof\n\
             open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp\n\
             theorem execution :\n    \
               execProg (entryProgForBody Captured.program 0) 10 { args := [] }\n      \
                 (fun outcome => outcome = Spec.expectedReturn) := rfl\n\
             theorem totalCorrectness : Spec.returnsEight Captured.program := by\n  \
               have ⟨post, terminates, out, returned, result⟩ :=\n    \
                 wellFormed_and_spec_of_wp (entryProgForBody Captured.program 0)\n      \
                   { args := [] } 10 (fun outcome => outcome = Spec.expectedReturn)\n      \
                   (wpProg_of_execProg execution)\n  \
               exact ⟨post, terminates, result ▸ returned⟩\n\
             theorem verify : Expected.claim := by\n  \
               refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, totalCorrectness⟩\n  \
               intro id body found\n  \
               cases id with\n  \
               | zero =>\n      \
                 have same : Captured.program.bodies[0] = body := Option.some.inj found\n      \
                 subst body\n      \
                 refine ⟨found, rfl, ?_⟩\n      \
                 intro args valid _\n      \
                 cases args with\n      \
                 | nil => exact totalCorrectness.1.1\n      \
                 | cons _ _ => cases valid\n  \
               | succ id => cases found\n\
             end Proof",
        ),
    )
    .unwrap();

    req["scope"] = json!({
        "kind": "selected_unit",
        "roots": [],
        "instantiations": [{"path": "layout_val", "args": ["u64"]}]
    });
    let ok_path = write_json_file(&work.join("ok_req.json"), &req);
    let ok_res = run_verify_strs(&staged, &["--request", ok_path.to_str().unwrap()]);
    let ok_receipt = expect_verified(&ok_res, "selected_unit_verified", true);
    assert!(ok_receipt.taint_reasons.is_empty(), "{ok_receipt:?}");

    // Post-monomorphization `const { assert!(size_of::<()>() > 0) }` must fail
    // closed during capture.
    req["scope"] = json!({
        "kind": "selected_unit",
        "roots": [],
        "instantiations": [{"path": "layout_val", "args": ["()"]}]
    });
    let bad_path = write_json_file(&work.join("bad_req.json"), &req);
    let bad_res = run_verify_strs(&staged, &["--request", bad_path.to_str().unwrap()]);
    crate::helpers::expect_failed(&bad_res, 2, "compiler_failed", Some("capture"), "");
}

#[test]
fn onboarding_init_and_diagnostic_hints_e2e() {
    use std::ffi::OsStr;

    use anneal_testkit::assertions::assert_outcome_exit;

    use crate::helpers::{verify_invocation, with_host_cargo_env};

    let cli = workspace_tools().cli.as_deref().expect("workspace cli binary");
    let staged = new_workspace("anneal-ux-e2e-").stage().unwrap();
    let dir = staged.work_dir();

    // 1. `cargo anneal init --standalone` produces a directly verifiable
    //    example.
    let standalone = dir.join("hello");
    let init_out = Command::new(cli)
        .args(["init", "--standalone", "--proof-dir"])
        .arg(&standalone)
        .output()
        .unwrap();
    assert!(
        init_out.status.success(),
        "init --standalone failed:\n{}",
        String::from_utf8_lossy(&init_out.stderr)
    );
    let mut pass_inv =
        verify_invocation(&[OsStr::new("--request"), standalone.join("request.json").as_os_str()]);
    if let Some(pb) = &workspace_tools().prebuilt_dir {
        pass_inv = pass_inv.arg("--prebuilt-dir").arg(pb);
    }
    let pass_raw = staged.exec(&pass_inv).unwrap();
    assert_outcome_exit(&pass_raw.process, 0).unwrap();
    let pass_stdout = String::from_utf8_lossy(&pass_raw.process.stdout);
    let pass_receipt: Value = serde_json::from_str(&pass_stdout).unwrap();
    assert_eq!(pass_receipt["status"], "selected_unit_verified", "{pass_receipt}");
    assert_eq!(pass_receipt["taint_reasons"], json!([]), "{pass_receipt}");

    // 2. Cargo `init` + unmodified starter proof emits a concise Lean
    //    placeholder hint, `example` in `Spec.lean` emits a spec-preflight
    //    hint, and `take_ref` capture emits a hint about references while
    //    preserving existing `detail` contracts.
    let krate = dir.join("crate_demo");
    fs::create_dir_all(krate.join("src")).unwrap();
    fs::create_dir_all(krate.join("empty_proof")).unwrap();
    fs::write(
        krate.join("Cargo.toml"),
        "[package]\nname = \"ux_demo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .unwrap();
    fs::write(krate.join("src/lib.rs"), "pub fn zero() -> u64 { 0 }\n").unwrap();

    let manifest = krate.join("Cargo.toml");
    let empty_proof_inv = with_host_cargo_env(
        &staged,
        verify_invocation(&[
            OsStr::new("--manifest-path"),
            manifest.as_os_str(),
            OsStr::new("--proof-dir"),
            krate.join("empty_proof").as_os_str(),
        ]),
    );
    let empty_proof_out = staged.exec(&empty_proof_inv).unwrap().process;
    assert_outcome_exit(&empty_proof_out, 1).unwrap();
    let empty_proof_receipt: Value = serde_json::from_slice(&empty_proof_out.stdout).unwrap();
    assert_eq!(empty_proof_receipt["phase"], "proof", "{empty_proof_receipt}");
    assert_eq!(
        empty_proof_receipt["detail"],
        "specification and theorem must have their declared source roles"
    );
    assert!(
        empty_proof_receipt["hint"].as_str().is_some_and(|h| h.contains("cargo anneal init")),
        "{empty_proof_receipt}"
    );

    let cargo_init = Command::new(cli).current_dir(&krate).arg("init").output().unwrap();
    assert!(cargo_init.status.success());

    let proof_dir = krate.join("proof");
    let mut hole_inv = with_host_cargo_env(
        &staged,
        verify_invocation(&[
            OsStr::new("--manifest-path"),
            manifest.as_os_str(),
            OsStr::new("--proof-dir"),
            proof_dir.as_os_str(),
        ]),
    );
    if let Some(pb) = &workspace_tools().prebuilt_dir {
        hole_inv = hole_inv.arg("--prebuilt-dir").arg(pb);
    }
    let hole_out = staged.exec(&hole_inv).unwrap().process;
    assert_outcome_exit(&hole_out, 1).unwrap();
    let hole_receipt: Value = serde_json::from_slice(&hole_out.stdout).unwrap();
    assert_eq!(hole_receipt["status"], "proof_failed", "{hole_receipt}");
    assert!(hole_receipt.get("reason").is_none(), "{hole_receipt}");
    assert!(
        hole_receipt["hint"]
            .as_str()
            .is_some_and(|h| h.contains("Proof.lean:") && h.contains("Complete the remaining proof")),
        "{hole_receipt}"
    );

    let spec_path = krate.join("proof/Spec.lean");
    let orig_spec = fs::read_to_string(&spec_path).unwrap();
    fs::write(&spec_path, format!("{orig_spec}\nexample : True := trivial\n")).unwrap();
    let spec_out = staged.exec(&hole_inv).unwrap().process;
    assert_outcome_exit(&spec_out, 1).unwrap();
    let spec_receipt: Value = serde_json::from_slice(&spec_out.stdout).unwrap();
    assert!(
        spec_receipt["detail"].as_str().unwrap().contains("Lean.Parser.Command.example"),
        "{spec_receipt}"
    );
    assert!(
        spec_receipt["hint"].as_str().is_some_and(|h| h.contains("`example`")),
        "{spec_receipt}"
    );

    fs::write(krate.join("src/lib.rs"), "pub fn take_ref(x: &[&u64]) -> u64 { *x[0] }\n").unwrap();
    let ref_out = staged.exec(&hole_inv).unwrap().process;
    assert_outcome_exit(&ref_out, 1).unwrap();
    let ref_receipt: Value = serde_json::from_slice(&ref_out.stdout).unwrap();
    assert_eq!(ref_receipt["phase"], "capture", "{ref_receipt}");
    assert!(
        ref_receipt["hint"]
            .as_str()
            .is_some_and(|h| h.contains("`take_ref`") && h.contains("`Box`es of references")),
        "{ref_receipt}"
    );
}

const V2_STARTER_SOURCE: &[u8] = br#"pub fn load(x: &u64) -> u64 { *x }

pub fn unchecked(xs: &[u64], i: usize) -> u64 {
    unsafe { *xs.get_unchecked(i) }
}

pub fn detect() -> bool {
    std::is_x86_feature_detected!("avx2") && std::is_x86_feature_detected!("avx512f")
}
"#;

/// Stage `files` for runs whose proofs use an automatic checker. Every run
/// replays the soundness proof of the checker, which can take longer than the
/// default limit of the suite on a busy machine.
fn stage_for_checkers(prefix: &str, files: &[(&str, &[u8])]) -> anneal_testkit::StagedWorkspace {
    let limit = std::time::Duration::from_secs(900);
    let mut builder = anneal_testkit::WorkspaceBuilder::new(prefix, limit).unwrap();
    for (path, contents) in files {
        builder.write_work_file(path, contents).unwrap();
    }
    builder.stage().unwrap()
}

/// Stage a crate with the untouched starter of `init` with `args`, and the
/// `verify` invocation for it.
fn staged_starter(
    source: &[u8],
    args: &[&str],
) -> (anneal_testkit::StagedWorkspace, anneal_testkit::Invocation) {
    use crate::helpers::{verify_invocation, with_host_cargo_env};

    let manifest = b"[package]\nname = \"demo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
    let staged =
        stage_for_checkers("anneal-init-v2-", &[("Cargo.toml", manifest), ("src/lib.rs", source)]);
    let cli = workspace_tools().cli.as_deref().unwrap();
    let init = Command::new(cli)
        .current_dir(staged.work_dir())
        .arg("init")
        .args(args)
        .output()
        .unwrap();
    assert!(init.status.success(), "{init:?}");
    let verify = verify_invocation(&[])
        .arg("--manifest-path=Cargo.toml")
        .arg("--proof-dir=proof")
        // The command that `init --replace` prints has the same limit.
        .arg("--max-proof-export-bytes=402653184");
    let verify = with_host_cargo_env(&staged, verify);
    (staged, verify)
}

#[test]
fn init_profile_v2_reaches_body_goals_with_and_without_x86_detection() {
    use crate::helpers::{expect_failed, run_verify_inv};

    // The same starter must fit every capture. Selecting only `unchecked` keeps
    // Profile v2 but removes the detectors from the program. The starter proves
    // neither capture by itself.
    let (staged, verify) = staged_starter(V2_STARTER_SOURCE, &["--profile", "v2"]);
    let unchecked = verify.clone().arg("--select").arg("unchecked");
    for (inv, detects) in [(verify, true), (unchecked, false)] {
        let run = run_verify_inv(&staged, &inv);
        let failure =
            expect_failed(&run, 1, "proof_failed", Some("audit"), "BodyVerifiedWithCallSafetyV2");
        assert!(
            failure.hint.as_deref().is_some_and(|h| h.contains("Complete the remaining proof")),
            "{failure:?}"
        );
        let mut saw_captured = false;
        let mut saw_machine = false;
        for line in failure.detail.lines().map(str::trim).filter(|line| line.starts_with('{')) {
            let msg: Value = serde_json::from_str(line).unwrap();
            if msg["severity"] != "error" {
                continue;
            }
            let kind = msg["kind"].as_str().unwrap();
            assert!(matches!(kind, "Elab.synthPlaceholder" | "Tactic.unsolvedGoals"), "{msg}");
            let goal = msg["data"].as_str().unwrap();
            assert!(goal.contains("BodyVerifiedWithCallSafetyV2"), "{goal}");
            saw_captured |= goal.contains("Captured.program.bodies");
            saw_machine |= goal.contains("onX86Machine");
        }
        assert!(saw_captured, "{failure:?}");
        assert_eq!(saw_machine, detects, "{failure:?}");
    }
}

/// The same starter fits a program with a function that can store a reference
/// in the memory of its caller, also if the program detects x86 features.
#[test]
fn init_profile_v2_reaches_the_goals_about_stored_references() {
    use crate::helpers::{
        expect_failed, run_verify_inv, stage_work_files, verify_invocation, with_host_cargo_env,
    };

    let manifest = b"[package]\nname = \"demo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
    let source = br#"pub fn store<'a>(slot: &mut &'a u64, x: &'a u64) { *slot = x; }

pub fn detect() -> bool { std::is_x86_feature_detected!("avx2") }
"#;
    let staged =
        stage_work_files("anneal-init-refs-", &[("Cargo.toml", manifest), ("src/lib.rs", source)]);
    let cli = workspace_tools().cli.as_deref().unwrap();
    let init = Command::new(cli)
        .current_dir(staged.work_dir())
        .args(["init", "--profile", "v2"])
        .output()
        .unwrap();
    assert!(init.status.success(), "{init:?}");

    let verify = with_host_cargo_env(
        &staged,
        verify_invocation(&[]).arg("--manifest-path=Cargo.toml").arg("--proof-dir=proof"),
    );
    // Selecting only `store` removes the detector from the program.
    for (inv, detects) in [(verify.clone(), true), (verify.arg("--select").arg("store"), false)] {
        let run = run_verify_inv(&staged, &inv);
        let failure = expect_failed(&run, 1, "proof_failed", Some("audit"), "LeavesCallersSafeV2");
        let mut goals = Vec::new();
        for line in failure.detail.lines().map(str::trim).filter(|line| line.starts_with('{')) {
            let msg: Value = serde_json::from_str(line).unwrap();
            if msg["severity"] != "error" {
                continue;
            }
            let kind = msg["kind"].as_str().unwrap();
            assert!(matches!(kind, "Elab.synthPlaceholder" | "Tactic.unsolvedGoals"), "{msg}");
            goals.push(msg["data"].as_str().unwrap().to_owned());
        }
        let machine = "(onX86Machine Captured.program has)";
        for (goal, expected) in [
            ("BodyVerifiedWithCallSafetyV2 Captured.program", true),
            ("LeavesCallersSafeV2 Captured.program", true),
            (&format!("BodyVerifiedWithCallSafetyV2 {machine}"), detects),
            (&format!("LeavesCallersSafeV2 {machine}"), detects),
        ] {
            let found = goals.iter().any(|g| g.contains(goal));
            assert_eq!(found, expected, "{goal}, detects {detects}: {goals:#?}");
        }
    }
}

/// The starter proves safe code that `Anneal.AutoV2` supports as it is.
#[test]
fn init_profile_v2_proves_safe_code_without_edits() {
    use crate::helpers::{expect_verified, run_verify_inv};

    let (staged, verify) = staged_starter(V2_STARTER_SOURCE, &["--profile", "v2"]);
    let run = run_verify_inv(&staged, &verify.arg("--select").arg("load"));
    expect_verified(&run, "selected_unit_verified", true);
}

/// The starter of `init --replace` proves that one function can take the place
/// of another if `Anneal.EquivV2` can match the two. Otherwise it leaves their
/// comparison as a hole.
#[test]
fn init_replace_states_a_claim_about_two_functions() {
    use crate::helpers::{expect_failed, expect_verified, run_verify_inv};

    let source = b"pub fn mix(xs: &[u8; 2]) -> u8 { xs[0] ^ xs[1] }\n\
                   pub fn mix_swapped(xs: &[u8; 2]) -> u8 { xs[1] ^ xs[0] }\n\
                   pub fn first(xs: &[u8; 2]) -> u8 { xs[0] }\n";
    let starter = |replacement: &str| {
        let (staged, verify) = staged_starter(source, &["--replace", "mix", replacement]);
        let inv = verify.arg("--select").arg("mix").arg("--select").arg(replacement);
        run_verify_inv(&staged, &inv)
    };
    expect_verified(&starter("mix_swapped"), "selected_unit_verified", true);

    let run = starter("first");
    let hole = "Spec.specs.property Captured.program";
    let failure = expect_failed(&run, 1, "proof_failed", Some("audit"), hole);
    assert!(!failure.detail.contains("BodyVerifiedWithCallSafetyV2"), "{failure:?}");
}

/// The starter of `init --replace` also fits functions that can store a
/// reference in the memory of their caller, and programs that detect x86
/// features. It leaves all their goals open.
#[test]
fn init_replace_reaches_the_goals_of_other_programs() {
    use crate::helpers::{expect_failed, run_verify_inv};

    let source = br#"pub fn store<'a>(slot: &mut &'a u64, x: &'a u64) { *slot = x; }

pub fn store_twice<'a>(slot: &mut &'a u64, x: &'a u64) { *slot = x; *slot = x; }

pub fn detect() -> bool { std::is_x86_feature_detected!("avx2") }
"#;
    let (staged, verify) = staged_starter(source, &["--replace", "store", "store_twice"]);
    let both = verify.clone().arg("--select=store").arg("--select=store_twice");
    for (inv, detects) in [(verify, true), (both, false)] {
        let run = run_verify_inv(&staged, &inv);
        let failure = expect_failed(&run, 1, "proof_failed", Some("audit"), "LeavesCallersSafeV2");
        let mut goals = String::new();
        for line in failure.detail.lines().map(str::trim).filter(|line| line.starts_with('{')) {
            let message: Value = serde_json::from_str(line).unwrap();
            if message["severity"] == "error" {
                let kind = message["kind"].as_str().unwrap();
                let open = matches!(kind, "Elab.synthPlaceholder" | "Tactic.unsolvedGoals");
                assert!(open, "{message}");
                goals += message["data"].as_str().unwrap();
            }
        }
        let machine = "(onX86Machine Captured.program has)";
        for (goal, expected) in [
            ("Spec.specs.property Captured.program", true),
            ("LeavesCallersSafeV2 Captured.program", true),
            (&format!("Spec.specs.property {machine}"), detects),
            (&format!("LeavesCallersSafeV2 {machine}"), detects),
        ] {
            assert_eq!(goals.contains(goal), expected, "{goal}, detects {detects}: {goals}");
        }
    }
}

/// The starter of `init --baseline-manifest-path` proves that a function can
/// take the place of the same function in another revision, whose callee also
/// differs. The receipt binds the sources of both revisions, and the command
/// adds nothing to their source trees. Other revisions are not accepted.
#[test]
fn init_compares_a_function_with_another_revision() {
    use std::ffi::OsStr;

    use crate::helpers::{
        ALLOW_CANDIDATE_CARTRIDGES, expect_failed, expect_verified, run_verify_inv, sha256_hex,
        verify_invocation, with_host_cargo_env,
    };

    const AARCH64: &str = "aarch64-unknown-linux-gnu";
    let manifest = b"[package]\nname = \"demo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
    let old = b"fn weight(x: u8) -> u8 { x ^ 0x1d }\n\
                pub fn mix(xs: &[u8; 2]) -> u8 { let y = xs[1]; weight(xs[0]) ^ y }\n";
    let new = b"pub fn added(x: &u8) -> u8 { *x }\n\
                pub fn mix(xs: &[u8; 2]) -> u8 { let y = xs[1]; y ^ weight(xs[0]) }\n\
                fn weight(x: u8) -> u8 { 0x1d ^ x }\n";
    let revisions: [(&str, &[u8]); 4] = [
        ("old/Cargo.toml", manifest),
        ("old/src/lib.rs", old),
        ("new/Cargo.toml", manifest),
        ("new/src/lib.rs", new),
    ];
    let staged = stage_for_checkers("anneal-init-baseline-", &revisions);
    let work = staged.work_dir();
    let options = [
        "--manifest-path=new/Cargo.toml",
        "--baseline-manifest-path=old/Cargo.toml",
        "--select=mix",
        "--proof-dir=proof",
    ];
    let cli = workspace_tools().cli.as_deref().unwrap();
    let init = Command::new(cli).current_dir(work).arg("init").args(options).output().unwrap();
    assert!(init.status.success(), "{init:?}");

    let invocation = |artifacts: &str| {
        let verify = verify_invocation(&options.map(OsStr::new))
            .arg("--max-proof-export-bytes=402653184")
            .arg("--artifacts")
            .arg(artifacts);
        with_host_cargo_env(&staged, verify)
    };
    let verify = invocation("artifacts");
    let run = run_verify_inv(&staged, &verify);
    let verified = expect_verified(&run, "selected_unit_verified", true);
    let mix = |program: &str| json!({"program": program, "function": "rust-path-v1::mix"});
    assert_eq!(
        verified.audit["replacements"],
        json!([{"original": mix("baseline"), "replacement": mix("captured")}])
    );
    let baseline = verified.baseline.as_ref().unwrap();
    for (sources, lib) in [(&baseline["sources"], &old[..]), (&verified.sources, &new[..])] {
        let expected = json!([{"relative_path": "src/lib.rs", "sha256": sha256_hex(lib)}]);
        assert_eq!(*sources, expected, "{verified:?}");
    }
    assert_ne!(baseline["capture_sha256"], json!(verified.capture_sha256));
    let names = "not by the names of fields and variants";
    assert!(verified.assumptions.iter().any(|line| line.contains(names)), "{verified:?}");
    for configuration in [&baseline["configuration"], &json!(verified.configuration)] {
        assert_eq!(configuration["target"], "x86_64-unknown-linux-gnu", "{verified:?}");
    }

    for (path, contents) in revisions {
        assert_eq!(fs::read(work.join(path)).unwrap(), contents, "{path}");
    }
    for (dir, entries) in [("old", 2), ("old/src", 1), ("new", 2), ("new/src", 1)] {
        assert_eq!(fs::read_dir(work.join(dir)).unwrap().count(), entries, "{dir}");
    }

    let inspect = |receipt: &[u8], options: &[&str]| {
        fs::write(work.join("receipt.json"), receipt).unwrap();
        Command::new(cli)
            .current_dir(work)
            .args(["inspect", "receipt.json", "--check", "--unknown-fields=deny"])
            .args(["--verify-artifacts=artifacts", ALLOW_CANDIDATE_CARTRIDGES])
            .args(options)
            .output()
            .unwrap()
    };
    let accepted = inspect(&run.process.stdout, &["--require-exact-artifacts"]);
    assert!(accepted.status.success(), "{accepted:?}");
    // A receipt without any trace of the baseline contradicts the request.
    let mut hidden: Value = serde_json::from_slice(&run.process.stdout).unwrap();
    hidden.as_object_mut().unwrap().remove("baseline");
    let assumptions = hidden["assumptions"].as_array_mut().unwrap();
    assumptions.retain(|line| !line.as_str().unwrap().contains("the baseline"));
    let audit = hidden["audit"].as_object_mut().unwrap();
    audit.remove("replacements");
    for field in ["sources", "subjectClosure"] {
        audit[field].as_array_mut().unwrap().retain(|m| m["module"] != "Captured.Baseline");
    }
    let rejected = inspect(hidden.to_string().as_bytes(), &[]);
    assert!(!rejected.status.success(), "{rejected:?}");
    let message =
        String::from_utf8_lossy(&rejected.stdout) + String::from_utf8_lossy(&rejected.stderr);
    assert!(message.contains("must have a `baseline` exactly if"), "{message}");

    // Each run replaces the artifacts of the one before. The last ones repeat
    // the retained request for another target.
    fs::copy(work.join("artifacts/request.json"), work.join("request.json")).unwrap();
    let verify = verify.arg("--overwrite-artifacts");
    let compare_with = |old: &str| {
        fs::write(work.join("old/src/lib.rs"), old).unwrap();
        run_verify_inv(&staged, &verify)
    };
    let scalar = compare_with("pub fn mix(x: u8) -> u8 { x }\n");
    expect_failed(&scalar, 1, "unsupported", Some("capture"), "must have MIR Profile v2");
    let exported = compare_with("pub extern \"C\" fn mix(xs: &[u8; 2]) -> u8 { xs[0] }\n");
    expect_failed(&exported, 1, "unsupported", Some("capture"), "nor foreign-ABI exports");
    let refused = compare_with("pub fn mix(xs: &[u8; 2]) -> u8 { println!(\"\"); xs[0] }\n");
    let refused = expect_failed(&refused, 1, "unsupported", Some("capture"), "");
    let detail: Value = serde_json::from_str(&refused.detail).unwrap();
    assert_eq!(detail["program"], "baseline", "{detail}");
    assert!(!detail["unsupported"].as_array().unwrap().is_empty(), "{detail}");
    fs::remove_file(work.join("old/Cargo.toml")).unwrap();
    let missing = "cannot capture the baseline: cannot inspect Cargo manifest old/Cargo.toml";
    for (verify, phase) in [(&verify, "retention"), (&invocation("fresh"), "cargo")] {
        let run = run_verify_inv(&staged, verify);
        expect_failed(&run, 2, "tool_failed", Some(phase), missing);
    }
    let other = "pub fn mix(xs: &[u8; 2]) -> u8 { xs[0] ^ xs[1] }\n";
    fs::write(work.join("old/src/lib.rs"), other).unwrap();
    let json_file = |path: &str| -> Value {
        serde_json::from_slice(&fs::read(work.join(path)).unwrap()).unwrap()
    };
    // Both revisions can use the same library.
    let rustc = workspace_tools().sysroot.join("bin/rustc");
    let args = ["dep.rs", "--crate-type=rlib", "--target", AARCH64, "-o", "externs/libdep.rlib"];
    fs::create_dir(work.join("externs")).unwrap();
    fs::write(work.join("dep.rs"), "#![no_std]\n").unwrap();
    let build = Command::new(rustc).current_dir(work).args(args).output().unwrap();
    assert!(build.status.success(), "{build:?}");
    let digest = sha256_hex(&fs::read(work.join("externs/libdep.rlib")).unwrap());
    let mut request = json_file("request.json");
    for revision in ["", "/baseline"] {
        request.pointer_mut(revision).unwrap()["compilation"]["externs"] =
            json!({"dep": {"path": "externs/libdep.rlib", "sha256": digest}});
    }
    let mut compile_for_aarch64 = |revision: &str| {
        request.pointer_mut(revision).unwrap()["compilation"]["target"] = json!(AARCH64);
        fs::write(work.join("request.json"), request.to_string()).unwrap();
        let options = ["--request=request.json", "--artifacts=artifacts", "--overwrite-artifacts"];
        run_verify_inv(&staged, &verify_invocation(&options.map(OsStr::new)))
    };
    // Both revisions must have the same target.
    let refused = compile_for_aarch64("");
    expect_failed(&refused, 1, "unsupported", Some("request"), "with the same `target`");
    let other = compile_for_aarch64("/baseline");
    let hole = "(Spec.specs Captured.Baseline.program).property Captured.program";
    expect_failed(&other, 1, "proof_failed", Some("audit"), hole);
    for capture in ["artifacts/capture/capture.json", "artifacts/baseline/capture/capture.json"] {
        let configuration = &json_file(capture)["configuration"];
        assert_eq!(configuration["target"], AARCH64, "{capture}");
        assert_eq!(configuration["externs"], json!({"dep": digest}), "{capture}");
    }
}
