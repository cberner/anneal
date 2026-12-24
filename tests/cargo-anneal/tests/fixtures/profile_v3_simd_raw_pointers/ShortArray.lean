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
import Anneal.MirWp.TbFraming

/-!
If an array of `xor32` has less than the 32 bytes that the function loads or
stores, no proof of the claim exists. A valid caller makes the call undefined.

The theorem `verify` below is wrong. `cargo anneal verify` checks everything
before it, and must then fail.
-/

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Anneal.MirWp

-- `xor32` makes raw pointers from references. So the claim is about runs that
-- end with the check of `tbEndRun` (`ofRunsTb`).
attribute [local instance] watchedRuns

/-- The lengths of the two arrays in the captured crate. -/
noncomputable def lengths : Nat × Nat := (31, 32)

/-- A caller with one allocation for each array. -/
noncomputable def caller : Query :=
  let ptr (id : AllocId) : Val := .ptr ⟨some id, 0, .isize⟩
  let zeros (id : AllocId) (n : Nat) : Allocation :=
    { allocId := id, alignLog2 := 0, mutability := .mut
      bytes := List.replicate n (.init 0 none) }
  ⟨[ptr 1, ptr 2], ⟨[zeros 1 lengths.1, zeros 2 lengths.2]⟩⟩

theorem caller_valid : ClaimEntryTb Captured.body_1 caller :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, rfl⟩, by decide +kernel⟩

noncomputable abbrev xor32 : Program := entryProgForBody Captured.program 1

/-- The execution for this caller ends in undefined behavior. -/
noncomputable def faults : Bool :=
  match initStateTbWith xor32 {} caller with
  | .ok s =>
    match runStepsLoopTb xor32 {} 60 s with
    | .fault .undefined => true
    | _ => false
  | .error _ => false

theorem xor32_undefined : ¬ WellFormedTbWith xor32 {} caller := by
  have h : faults = true := by decide +kernel
  unfold faults at h
  split at h
  · next s hs =>
    split at h
    · next hr =>
      exact (runProgramTbWith_fault_implies_ub _ _ _ _ .undefined s
        (fun h => nomatch h) hs hr).2
    · cases h
  · cases h

theorem claim_is_false : ¬ Expected.claim := by
  intro ⟨_, _, h, _⟩
  let ⟨i, _, hi, _, hid, _, _, hwf, _⟩ :=
    h.1.2.2.2.1 _ (.tail _ (.head _))
  match i, hi with
  | 0, hi => cases hi; exact absurd hid (by decide)
  | 1, hi =>
    cases hi
    exact xor32_undefined (hwf caller caller_valid fun _ => True.intro).left
  | 2, hi => cases hi; exact absurd hid (by decide)
  | _ + 3, hi => cases hi

theorem verify : Expected.claim := claim_is_false

end Proof
