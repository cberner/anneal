// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! A crate whose result depends on the byte order of the machine.
//!
//! The bundled `Anneal` library is about little-endian machines. This proof is
//! about both byte orders, so it uses only `Trusted`.

use std::fs;

use anneal_testkit::assert_rejected;
use serde_json::json;
use tempfile::TempDir;

use super::common::*;

/// `first_byte` returns the first byte of `0x0102_0304` in memory.
const LIB: &str = "#![no_std]
#[allow(unnecessary_transmutes)]
pub fn first_byte() -> u8 {
    let bytes: [u8; 4] = unsafe { core::mem::transmute(0x0102_0304_u32) };
    bytes[0]
}
";

/// `DECLARE` declares the machine, and `BYTE` is the result there.
const SPEC: &str = r#"prelude
import Trusted.MirAst
import Trusted.MirSemantics

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

DECLARE
def specs : SpecsV2 :=
  {
    safety := fun _ _ => True
    property := fun prog =>
      ∃ b, Trusted.MirSemantics.getElem? prog.bodies 0 = some b ∧
        b.identity = "rust-path-v1::first_byte" ∧
        ∀ q, ValidEntryArgsV2 b q →
          ∃ cm, BehaviorV2 (entryProgForBody prog 0) q
            (TerminalOut.returned ⟨.scalar ⟨.i8, false, BitVec.ofNat 128 BYTE⟩, cm⟩)
  }

end Spec
"#;

/// Runs the program on both machines, where `little` and `big` give the result.
/// `CLAIM` is the one for the machine of the target, on which the claim runs
/// the program. `PROPERTY` is the one for the machine that `Spec` describes.
const PROOF: &str = r#"prelude
import Init.Data.Nat.Lemmas
import Init.Data.List.Lemmas
import Spec
import Expected

namespace Proof

open Trusted.MirAst Trusted.MirSemantics

private noncomputable abbrev prog : Program := entryProgForBody Captured.program 0

private noncomputable abbrev start (cm : CallerMemory) : State :=
  { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 0,
                 locals := [.immediate none, .dead, .dead, .immediate none] }]
    callerMem := cm
    mem := entryMemoryWithCaller cm }

private theorem zero (s : State) : ValidChoiceV2 prog s 0 := by
  unfold ValidChoiceV2
  cases isFmtWriteStrStepV2 prog s with
  | true => exact Or.inl rfl
  | false => rfl

section Machine
variable [ByteOrder]

private noncomputable def run : Nat → State → StepResult State TerminalOut
  | 0, _ => .fault .unsupported
  | n + 1, s =>
    match evalStepV2 prog s with
    | .step t => run n t
    | r => r

private theorem choice {s : State} {r : StepResult State TerminalOut} {c : Choice}
    (h : evalStepV2 prog s = r) (hr : r ≠ .fault .unsupported) :
    evalStepV2Choice prog c s = r := by
  unfold evalStepV2Choice
  rw [h]
  cases r with
  | step _ => rfl
  | done _ => rfl
  | fault k => cases k <;> first | rfl | exact absurd rfl hr

private theorem step_eq {s : State} {r r' : StepResult State TerminalOut}
    (h : evalStepV2 prog s = r) (hr : r ≠ .fault .unsupported) (hs : StepV2 prog s r') :
    r' = r := by
  let ⟨_, _, h'⟩ := hs
  exact h'.symm.trans (choice h hr)

private theorem next {n : Nat} {s : State} {out : TerminalOut} (h : run n s = .done out) :
    (∃ m t, evalStepV2 prog s = .step t ∧ run m t = .done out) ∨
      evalStepV2 prog s = .done out := by
  cases n with
  | zero => cases h
  | succ m =>
    unfold run at h
    cases he : evalStepV2 prog s with
    | step t => rw [he] at h; exact Or.inl ⟨m, t, rfl, h⟩
    | done o => rw [he] at h; exact Or.inr h
    | fault k => rw [he] at h; cases h

private theorem reached {n : Nat} {s u : State} {out : TerminalOut}
    (h : run n s = .done out) (hu : ReachesV2 prog s u) : ∃ m, run m u = .done out := by
  induction hu with
  | refl => exact ⟨n, h⟩
  | tail _ hs ih =>
    let ⟨m, hm⟩ := ih
    cases next hm with
    | inl h' =>
      let ⟨k, t, he, hk⟩ := h'
      have := step_eq he (fun h => by cases h) hs
      injection this with this
      subst this
      exact ⟨k, hk⟩
    | inr h' => cases step_eq h' (fun h => by cases h) hs

private theorem from_step {s t u : State} (hs : StepV2 prog s (.step t))
    (hu : ReachesV2 prog t u) : ReachesV2 prog s u := by
  induction hu with
  | refl => exact .tail (.refl s) hs
  | tail _ h ih => exact .tail ih h

private theorem last {out : TerminalOut} : (n : Nat) → (s : State) → run n s = .done out →
    ∃ u, ReachesV2 prog s u ∧ StepV2 prog u (.done out)
  | 0, _, h => by cases h
  | n + 1, s, h => by
    unfold run at h
    cases he : evalStepV2 prog s with
    | step t =>
      rw [he] at h
      let ⟨u, hu, hd⟩ := last n t h
      exact ⟨u, from_step ⟨0, zero s, choice he (fun h => by cases h)⟩ hu, hd⟩
    | done o =>
      rw [he] at h
      exact ⟨s, .refl s, 0, zero s, (choice he (fun h => by cases h)).trans h⟩
    | fault k => rw [he] at h; cases h

private abbrev byte (b : Nat) : Val := .scalar ⟨.i8, false, BitVec.ofNat 128 b⟩

private def Returns (b : Nat) : Prop :=
  ∀ q, ValidEntryArgsV2 Captured.body_0 q →
    WellFormedV2 prog q ∧ ∃ cm, BehaviorV2 prog q (.returned ⟨byte b, cm⟩)

private theorem returns {b : Nat} (n : Nat)
    (hi : ∀ cm, validCallerMemory cm = true →
      initStateV2 prog { args := [], callerMem := cm } = .ok (start cm))
    (h : ∀ cm, ∃ cm', run n (start cm) = .done (.returned ⟨byte b, cm'⟩)) : Returns b := by
  intro ⟨args, cm⟩ hq
  cases args with
  | cons _ _ => cases hq.2.1
  | nil =>
    have hi := hi cm hq.1
    let ⟨cm', h⟩ := h cm
    refine ⟨⟨⟨start cm, hi, fun u _ => ⟨0, zero u⟩⟩, ?_⟩, cm', ?_⟩
    · intro k hk
      unfold ReachesResultV2 at hk
      rw [hi] at hk
      let ⟨u, hu, hs⟩ := hk
      let ⟨m, hm⟩ := reached h hu
      cases next hm with
      | inl h' =>
        let ⟨_, _, he, _⟩ := h'
        cases step_eq he (fun h => by cases h) hs
      | inr h' => cases step_eq h' (fun h => by cases h) hs
    · unfold BehaviorV2 ReachesResultV2
      rw [hi]
      exact last n (start cm) h

end Machine

private theorem little : @Returns littleEndian 4 :=
  @returns littleEndian 4 16 (fun _ h => by unfold initStateV2; rw [h]; rfl) (fun _ => ⟨_, rfl⟩)

private theorem big : @Returns bigEndian 1 :=
  @returns bigEndian 1 16 (fun _ h => by unfold initStateV2; rw [h]; rfl) (fun _ => ⟨_, rfl⟩)

theorem verify : Expected.claim := by
  refine ⟨rfl, ?_⟩
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro i b hb
    cases i with
    | zero =>
      cases hb
      exact ⟨rfl, rfl, fun q hq _ => (CLAIM q hq).1⟩
    | succ i => cases i <;> cases hb
  · exact ⟨_, rfl, rfl, fun q hq => (PROPERTY q hq).2⟩

end Proof
"#;

/// The specification that declares the machine by `declare` and states the
/// result `property`, and a proof for a target whose machine has the result
/// `claim`. Each result is one of the theorems `little` and `big` of [`PROOF`].
fn sources(claim: &str, declare: &str, property: &str) -> (String, String) {
    let byte = if property == "big" { "1" } else { "4" };
    let spec = SPEC.replace("DECLARE", declare).replace("BYTE", byte);
    (spec, PROOF.replace("CLAIM", claim).replace("PROPERTY", property))
}

/// Verify the crate for `target` with a specification and a proof.
fn verify(name: &str, target: &str, (spec, proof): (String, String)) -> VerifyOutcome {
    let dir = TempDir::new().unwrap();
    let (rust, lean) = (dir.path().join("rust"), dir.path().join("lean"));
    for (path, text) in [
        (rust.join("lib.rs"), LIB),
        (lean.join("Spec.lean"), &spec),
        (lean.join("Proof.lean"), &proof),
    ] {
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }
    let mut request = structs_request(&rust, &lean, "first_byte_demo", json!({"kind": "crate"}));
    request["compilation"]["target"] = json!(target);
    run_request(dir.path(), name, &request)
}

/// A use of the bundled library for the machine of the target.
const WITH_ANNEAL: &str = "private theorem bundled {q : Query} {out : TerminalOut}
    (h : Anneal.MirWp.execProgV2 prog 16 q (fun o => o = out)) : BehaviorV2 prog q out :=
  (Anneal.MirWp.spec_and_behaviorV2_of_exec_eq h).2.1

";

/// On big-endian `target` the first byte is the highest one, and a proof with
/// `Trusted` verifies. Two mistakes are easy to make. A specification that
/// declares only the `layout` of the target describes a little-endian machine,
/// and the theorems of `Anneal` about executions are about the default machine.
/// Both fail with an error that names the two machines.
fn verifies_for_big_endian_and_rejects_default_machine(target: &str, layout: &str) {
    let verify = |name, sources| verify(name, target, sources);
    let declare = &format!("attribute [instance] bigEndian {layout}");
    verify("own", sources("big", declare, "big")).expect_ok("crate_verified");

    let declare_layout = &format!("attribute [instance] {layout}");
    let little = verify("little", sources("big", declare_layout, "little"));
    let needle = "specification declaration Spec.specs describes another machine than the target \
                  of Captured.program: Trusted.MirSemantics.littleEndian is not its \
                  Trusted.MirSemantics.ByteOrder";
    assert_rejected(&little.receipt, "proof_failed", Some("audit"), needle).unwrap();

    let (spec, proof) = sources("big", declare, "big");
    let proof = proof
        .replace("import Expected\n", "import Expected\nimport Anneal.MirWp\n")
        .replace("theorem verify", &format!("{WITH_ANNEAL}theorem verify"));
    let bundled = verify("bundled", (spec, proof));
    let own = &format!("@BehaviorV2 bigEndian {layout}");
    for needle in ["@BehaviorV2 littleEndian lp64Layout", own] {
        assert_rejected(&bundled.receipt, "proof_failed", Some("audit"), needle).unwrap();
    }
}

pub(crate) fn verifies_profile_v2_crate_for_aarch64_be_and_rejects_default_machine() {
    verifies_for_big_endian_and_rejects_default_machine(
        "aarch64_be-unknown-linux-gnu",
        "lp64Layout",
    );
}

pub(crate) fn verifies_profile_v2_crate_for_s390x_and_rejects_default_machine() {
    verifies_for_big_endian_and_rejects_default_machine("s390x-unknown-linux-gnu", "s390xLayout");
}

/// Lean proves what the program returns on a machine of either byte order. The
/// claim runs it on that of the target, so the auditor rejects a specification
/// that describes the other one.
pub(crate) fn rejects_profile_v2_specification_of_the_other_byte_order() {
    let x86 = "x86_64-unknown-linux-gnu";
    let own = verify("own", x86, sources("little", "", "little"));
    own.expect_ok("crate_verified");

    let declare = "attribute [instance] bigEndian";
    let other = verify("other", x86, sources("little", declare, "big"));
    let needle = "specification declaration Spec.specs describes another machine than the target \
                  of Captured.program: Trusted.MirSemantics.bigEndian is not its \
                  Trusted.MirSemantics.ByteOrder";
    assert_rejected(&other.receipt, "proof_failed", Some("audit"), needle).unwrap();
}
