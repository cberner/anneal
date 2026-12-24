// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Tests of the search that `verifyCallSafetyWiring` makes behind a Profile v2
//! claim root. They are here and not in `boundary_audit.rs`, which audits the
//! Lean files of this repository, because the search only runs for a claim.

use std::{fs, path::Path};

use anneal_audit::{TargetModule, TargetRole, sha256_bytes};

use super::{Fixture, spec_envelope_positive::stage_real_model_and_theory};

const ROOTS: [&str; 2] =
    ["Trusted.MirSemantics.CrateTheoremV2", "Trusted.MirSemantics.UnitTheoremV2"];

/// A proof of the claim `root`, whose first part states `claim` of the program
/// `p` and whose second part is `exits`. The model also has the declarations
/// `more`.
fn proof_of(root: &str, claim: &str, exits: &str, more: &str) -> Fixture {
    let mut f = Fixture::new(
        "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
         theorem Proof.verify : Expected.claim :=\n  \
           And.intro (And.intro rfl BitVec.and_self) rfl\n",
    );
    f.set(
        "Model",
        TargetRole::Model,
        &format!(
            "prelude\nimport Init.Data.BitVec.Basic\n\
             namespace Trusted.MirSemantics\n\
             structure CrateV2 where\n  \
               program : BitVec 8\n  \
               specs : BitVec 8 → Prop\n\
             {more}\
             def BodyVerifiedV2 (p : BitVec 8) : Prop := p.toNat = 7\n\
             def BodyVerifiedWithCallSafetyV2 (p : BitVec 8) : Prop := BodyVerifiedV2 p\n\
             def ProgramVerifiedV2 (p : BitVec 8) : Prop := {claim} p\n\
             def LeavesCallersSafeV2 (p : BitVec 8) : Prop := {exits}\n\
             def withCallersSafeV2 (exits claim : Prop) : Prop := claim ∧ exits\n\
             def CrateTheoremV2 (c : CrateV2) : Prop :=\n  \
               withCallersSafeV2 (LeavesCallersSafeV2 c.program)\n    \
                 (ProgramVerifiedV2 c.program ∧ c.specs c.program)\n\
             def UnitTheoremV2 (c : CrateV2) : Prop := CrateTheoremV2 c\n\
             end Trusted.MirSemantics\n"
        ),
    );
    f.request.canonical_root = root.into();
    f.set(
        "Expected",
        TargetRole::Expected,
        &format!(
            "prelude\nimport Captured\nimport Spec\n\
             def Expected.claim : Prop := {root} \
             (Trusted.MirSemantics.CrateV2.mk Captured.program Spec.specs)\n"
        ),
    );
    f
}

/// Neither part of a Profile v2 claim may state `BodyVerifiedV2` without the
/// safety of the calls: not the part about each body, and not the part about
/// what a call leaves its caller (`LeavesCallersSafeV2`).
#[test]
fn rejects_body_verified_outside_the_call_safety_barrier() {
    let run = |root: &str, claim: &str, exits: &str| proof_of(root, claim, exits, "");
    let guarded = "BodyVerifiedWithCallSafetyV2";
    for root in ROOTS {
        let report = run(root, guarded, "p = p").run().unwrap();
        assert_eq!(report["exactType"], true, "{root}: {report}");
        for (claim, exits, culprit) in [
            ("BodyVerifiedV2", "p = p", "ProgramVerifiedV2"),
            (guarded, "BodyVerifiedV2 p", "LeavesCallersSafeV2"),
        ] {
            run(root, claim, exits).reject_audit(&format!(
                "call-site safety guard: Trusted.MirSemantics.{culprit} references \
                 Trusted.MirSemantics.BodyVerifiedV2 outside \
                 Trusted.MirSemantics.BodyVerifiedWithCallSafetyV2"
            ));
        }
    }
}

/// The auditor refuses a claim if the search does not end within
/// `maxCallSafetyDecls` declarations. Here the fields of the structures `S{i}`
/// are too many: `D{i}` uses each field of `S{i}`, and it uses `D{i-1}`.
#[test]
fn rejects_a_claim_that_reaches_too_many_declarations() {
    const LIMIT: usize = 16384;
    const FIELDS: usize = 64;
    let structures: String = (0..LIMIT / FIELDS)
        .map(|i| {
            let fields: String = (0..FIELDS).map(|j| format!("  f{j} : Prop\n")).collect();
            let uses: String = (0..FIELDS).map(|j| format!("s.f{j} ∧ ")).collect();
            let rest = i.checked_sub(1).map_or("True".into(), |i| format!("∀ s, D{i} s"));
            format!("structure S{i} where\n{fields}def D{i} (s : S{i}) : Prop := {uses}{rest}\n")
        })
        .collect();
    let exits = format!("(fun _ : Prop => p = p) (∀ s, D{} s)", LIMIT / FIELDS - 1);
    proof_of(ROOTS[0], "BodyVerifiedWithCallSafetyV2", &exits, &structures).reject_audit(&format!(
        "call-site safety guard: more than {LIMIT} declarations reachable from {}",
        ROOTS[0]
    ));
}

/// Past `maxCallSafetyDecls` declarations the search fails, and the auditor
/// refuses every Profile v2 claim. So the real library must leave a quarter of
/// that limit free. The test prints how many declarations the search visits.
#[test]
fn call_safety_search_has_room_in_the_real_library() {
    let mut f = Fixture::new("");
    f.request.modules = stage_real_model_and_theory(&f.inner, false);
    for (module, role, source) in [
        (
            "Captured",
            TargetRole::Capture,
            "prelude\nimport Init.NotationExtra\nimport Trusted.MirAst\n\
             open Trusted.MirAst\n\
             def Captured.program : Program := {\n  \
               scope := .crate\n  \
               pointerWidthBits := 64\n  \
               mirProfileVersion := 2\n  \
               bodies := [{\n    \
                 argumentCount := 0\n    \
                 locals := [.unit]\n    \
                 basicBlocks := [{ statements := [], terminator := .return_ }]\n    \
                 isUnsafe := false\n    \
                 identity := \"demo::unit\"\n  \
               }]\n\
             }\n",
        ),
        (
            "Spec",
            TargetRole::Specification,
            "prelude\nimport Trusted.MirSemantics\n\
             def Spec.specs : Trusted.MirSemantics.SpecsV2 := {}\n",
        ),
        (
            "Expected",
            TargetRole::Expected,
            "prelude\nimport Captured\nimport Spec\n\
             def Expected.claim : Prop := Trusted.MirSemantics.CrateTheoremV2 \
             (Trusted.MirSemantics.CrateV2.mk Captured.program Spec.specs)\n",
        ),
        (
            "Proof",
            TargetRole::Proof,
            "prelude\nimport Expected\ntheorem Proof.verify : Expected.claim := sorry\n",
        ),
    ] {
        let rel = format!("case/{module}.lean");
        let path = f.inner.write_rel(Path::new(&rel), source.as_bytes()).unwrap();
        f.request.modules.push(TargetModule {
            module: module.into(),
            source: path,
            expected_sha256: sha256_bytes(source.as_bytes()),
            role,
        });
    }
    f.request.canonical_root = ROOTS[0].into();
    f.request.allow_sorry_in_proof = true;
    let mut checker = f.accepted_checker();

    let script = checker.stage().join("CallSafetySearch.lean");
    let library = checker.stage().join("lib");
    fs::write(
        &script,
        r#"import TrustedBoundary
open Lean TrustedBoundary

def probe (library : String) (roots : List Name) : IO Unit := do
  initSearchPath (← IO.appDir).parent.get! [System.FilePath.mk library]
  let env ← importModules #[{ module := `Trusted.MirSemantics.Boundary }] {}
    (trustLevel := 0) (loadExts := false) (level := .private)
  for root in roots do
    -- Whether the search ends within `limit` declarations.
    let fits (limit : Nat) : IO Bool := do
      match ← (findRefOutsideBarrier? env (fun _ => true) root
          `Trusted.MirSemantics.BodyVerifiedWithCallSafetyV2
          `Trusted.MirSemantics.BodyVerifiedV2 limit).toBaseIO with
      | .ok none => return true
      | .ok (some n) => throw <| IO.userError s!"{n} is outside the barrier"
      | .error _ => return false
    let mut low := 0
    let mut high := maxCallSafetyDecls
    unless ← fits high do throw <| IO.userError s!"{root}: more than {high}"
    while low + 1 < high do
      let mid := (low + high) / 2
      if ← fits mid then high := mid else low := mid
    IO.println s!"{root}: the search visits {high} of {maxCallSafetyDecls} declarations"
    if high * 4 > maxCallSafetyDecls * 3 then
      throw <| IO.userError s!"{root}: raise maxCallSafetyDecls, the search visits {high}"

#eval probe __LIBRARY__ [__ROOTS__]
"#
        .replace("__LIBRARY__", &format!("{:?}", library.to_string_lossy()))
        .replace("__ROOTS__", &ROOTS.map(|r| format!("`{r}")).join(", ")),
    )
    .unwrap();
    let control = checker.stage().join("control");
    let out = checker
        .process_with_path(
            "call-safety-search",
            &["-j1".into(), "-M4096".into(), script.to_string_lossy().into()],
            Some(control.as_os_str()),
        )
        .unwrap();
    println!("{out}");
    for root in ROOTS {
        assert!(out.contains(&format!("{root}: the search visits ")), "{out}");
    }
}
