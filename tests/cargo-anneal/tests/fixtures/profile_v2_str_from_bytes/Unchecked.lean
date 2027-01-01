-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Tactics
import Expected
import Anneal.MirWp

/-!
If `text` accepts a byte that is not UTF-8 on its own, no proof of the claim
exists. The model refuses the call that has such a byte.

The theorem `verify` below is wrong. `cargo anneal verify` checks everything
before it, and must then fail.
-/

namespace Proof

open Trusted.MirAst Trusted.MirSemantics

noncomputable abbrev prog : Program := entryProgForBody Captured.program 0

/-- A caller with the byte 0x80. -/
noncomputable def caller : Query :=
  ⟨[.ptr ⟨some 1, 0, .isize⟩], ⟨[{
    allocId := 1, alignLog2 := 0, mutability := .mut
    bytes := [.init 0x80 none] }]⟩⟩

theorem caller_valid : ValidEntryArgsV2 Captured.body_0 caller :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- The state in which the run from `s` stops. -/
noncomputable def stop : Nat → State → State
  | 0, s => s
  | n + 1, s =>
    match evalStepV2 prog s with
    | .step t => stop n t
    | _ => s

theorem valid_choice (s : State) : ValidChoiceV2 prog s 0 := by
  unfold ValidChoiceV2
  cases isFmtWriteStrStepV2 prog s with
  | true => exact Or.inl rfl
  | false => rfl

theorem reaches_stop {s₀ : State} : ∀ (n : Nat) {s : State},
    ReachesV2 prog s₀ s → ReachesV2 prog s₀ (stop n s)
  | 0, _, h => h
  | n + 1, s, h => by
    unfold stop
    cases hs : evalStepV2 prog s with
    | step t =>
      refine reaches_stop n (.tail h ⟨0, valid_choice s, ?_⟩)
      unfold evalStepV2Choice
      rw [hs]
    | done _ => exact h
    | fault _ => exact h

/-- The model refuses the call. -/
noncomputable def refused : Bool :=
  match initStateV2 prog caller with
  | .ok s =>
    match evalStepV2Choice prog 0 (stop 40 s) with
    | .fault .unsupported => true
    | _ => false
  | .error _ => false

theorem call_refused : ¬ WellFormedV2 prog caller := by
  intro ⟨_, h⟩
  have hr : refused = true := by decide +kernel
  unfold refused at hr
  apply h .unsupported
  unfold ReachesResultV2
  split at hr
  · next s hs =>
    rw [hs]
    split at hr
    · next hf =>
      exact ⟨_, reaches_stop 40 (.refl s), 0, valid_choice _, hf⟩
    · cases hr
  · cases hr

theorem claim_is_false : ¬ Expected.claim := by
  intro ⟨_, h⟩
  let ⟨_, _, hwf⟩ := h.2.2.2.2.2.1 0 Captured.body_0 rfl
  exact call_refused (hwf caller caller_valid fun _ => True.intro)

theorem verify : Expected.claim := claim_is_false

end Proof
