// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! A crate for a target whose data layout is not the default of the semantics.
//!
//! The captured module declares the layout of its target. The bundled `Anneal`
//! library is compiled for the default, so this proof uses only `Trusted`. The
//! texts are here and not among the fixtures, because `check_fixtures_lean.py`
//! captures those for x86-64.

use std::fs;

use anneal_testkit::VerifyReceipt;
use serde_json::json;
use tempfile::TempDir;

use super::common::*;

const ARMV7: &str = "armv7-unknown-linux-gnueabihf";

const LIB: &str = "#![no_std]\npub fn largest() -> usize { usize::MAX }\n";

const SPEC: &str = r#"prelude
import Trusted.MirAst
import Trusted.MirSemantics

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

def specs : SpecsV2 :=
  {
    safety := fun _ _ => True
    property := fun prog =>
      ∃ b, Trusted.MirSemantics.getElem? prog.bodies 0 = some b ∧
        b.identity = "rust-path-v1::largest" ∧
        ∀ q, @ValidEntryArgsV2 littleEndian arm32Layout b q →
          ∃ cm, @BehaviorV2 littleEndian arm32Layout (@entryProgForBody prog 0) q
            (TerminalOut.returned
              ⟨.scalar ⟨.isize, false, BitVec.ofNat 128 4294967295⟩, cm⟩)
  }

end Spec
"#;

const PROOF: &str = r#"prelude
import Init.Data.Nat.Lemmas
import Init.Data.List.Lemmas
import Spec
import Expected

namespace Proof

open Trusted.MirAst Trusted.MirSemantics

private theorem choice {p : Program} {s : State} {r : StepResult State TerminalOut} {c : Choice}
    (h : evalStepV2 p s = r) (hr : r ≠ .fault .unsupported) : evalStepV2Choice p c s = r := by
  unfold evalStepV2Choice
  rw [h]
  cases r with
  | step _ => rfl
  | done _ => rfl
  | fault k => cases k <;> first | rfl | exact absurd rfl hr

private theorem zero (p : Program) (s : State) : ValidChoiceV2 p s 0 := by
  unfold ValidChoiceV2
  cases isFmtWriteStrStepV2 p s with
  | true => exact Or.inl rfl
  | false => rfl

private theorem two_steps {p : Program} {q : Query} {s t : State} {out : TerminalOut}
    (hi : initStateV2 p q = .ok s) (h1 : evalStepV2 p s = .step t)
    (h2 : evalStepV2 p t = .done out) : WellFormedV2 p q ∧ BehaviorV2 p q out := by
  have from1 : ∀ {r}, StepV2 p s r → r = .step t := fun ⟨_, _, h⟩ =>
    h.symm.trans (choice h1 (fun h => by cases h))
  have from2 : ∀ {r}, StepV2 p t r → r = .done out := fun ⟨_, _, h⟩ =>
    h.symm.trans (choice h2 (fun h => by cases h))
  have reach : ∀ {u}, ReachesV2 p s u → u = s ∨ u = t := by
    intro u hu
    induction hu with
    | refl => exact Or.inl rfl
    | tail _ hs ih =>
      cases ih with
      | inl h => subst h; have := from1 hs; injection this with this; exact Or.inr this
      | inr h => subst h; have := from2 hs; cases this
  refine ⟨⟨⟨s, hi, fun u _ => ⟨0, zero p u⟩⟩, ?_⟩, ?_⟩
  · intro k hk
    unfold ReachesResultV2 at hk
    rw [hi] at hk
    let ⟨u, hu, hs⟩ := hk
    cases reach hu with
    | inl h => subst h; cases from1 hs
    | inr h => subst h; cases from2 hs
  · unfold BehaviorV2 ReachesResultV2
    rw [hi]
    exact ⟨t, .tail (.refl s) ⟨0, zero p s, choice h1 (fun h => by cases h)⟩,
      ⟨0, zero p t, choice h2 (fun h => by cases h)⟩⟩

private noncomputable abbrev state (q : Query) (at_ : Nat) (ret : Option Val) : State :=
  { frames := [{ defId := 0, blockIdx := 0, stmtIdx := at_, locals := [.immediate ret] }]
    callerMem := q.callerMem
    mem := entryMemoryWithCaller q.callerMem }

private abbrev max : Val := .scalar ⟨.isize, false, BitVec.ofNat 128 4294967295⟩

private theorem largest (q : Query) (h : ValidEntryArgsV2 Captured.body_0 q) :
    WellFormedV2 (entryProgForBody Captured.program 0) q ∧
      ∃ cm, BehaviorV2 (entryProgForBody Captured.program 0) q (.returned ⟨max, cm⟩) := by
  have hc := h.1
  have ha := h.2.1
  cases hq : q.args with
  | cons _ _ => rw [hq] at ha; cases ha
  | nil =>
    have hi : initStateV2 (entryProgForBody Captured.program 0) q = .ok (state q 0 none) := by
      unfold initStateV2; rw [hc, hq]; rfl
    have := two_steps (out := .returned ⟨max, extractReturnMemoryV2 q.callerMem
      (entryMemoryWithCaller q.callerMem) [.immediate (some max)]⟩) (t := state q 1 (some max))
      hi rfl rfl
    exact ⟨this.1, _, this.2⟩

theorem verify : Expected.claim := by
  refine ⟨rfl, ?_⟩
  change ProgramVerifiedV2 Captured.program Spec.specs
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro i b hb
    cases i with
    | zero =>
      cases hb
      exact ⟨rfl, rfl, fun q hq _ => (largest q hq).1⟩
    | succ i => cases i <;> cases hb
  · exact ⟨_, rfl, rfl, fun q hq => (largest q hq).2⟩

end Proof
"#;

/// Verifies on an x86-64 host that `usize::MAX` has 32 bits on armv7, and
/// rejects the value that it has on a 64-bit target.
pub(crate) fn verifies_profile_v2_crate_for_armv7_and_rejects_64_bit_value() {
    let dir = TempDir::new().unwrap();
    let (rust, lean) = (dir.path().join("rust"), dir.path().join("lean"));
    for (path, text) in [
        (rust.join("lib.rs"), LIB),
        (lean.join("Spec.lean"), SPEC),
        (lean.join("Proof.lean"), PROOF),
    ] {
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }
    let mut request = structs_request(&rust, &lean, "largest_demo", json!({"kind": "crate"}));
    request["compilation"]["target"] = json!(ARMV7);

    let ok = run_request(dir.path(), "armv7", &request);
    ok.expect_ok("crate_verified");
    let VerifyReceipt::Verified(verified) = &ok.receipt else {
        panic!("expected verified receipt, got {:?}", ok.receipt);
    };
    assert_eq!(verified.configuration["target"], ARMV7, "{:?}", verified.configuration);

    let wide = SPEC.replace("4294967295", "18446744073709551615");
    assert_ne!(wide, SPEC);
    fs::write(lean.join("Spec.lean"), wide).unwrap();
    run_request(dir.path(), "armv7-wide", &request).expect_proof_failed();
}
