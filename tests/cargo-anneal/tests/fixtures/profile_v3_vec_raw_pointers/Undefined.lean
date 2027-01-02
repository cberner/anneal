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
A caller for which a wrong variant of `pair_mut` or `get_pair_mut` has undefined
behavior, so that no proof of the claim exists.

The theorem `verify` below is wrong. `cargo anneal verify` checks everything
before it, and must then fail.
-/

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Anneal.MirWp

-- The function uses raw pointers. So the claim is about runs that end with the
-- check of `tbEndRun` (`ofRunsTb`).
attribute [local instance] watchedRuns

/-- The rows that the caller asks for. -/
noncomputable def rows : Nat × Nat := (1, 1)

/-- The numbers after the vector in `self`. -/
noncomputable def fields : List Nat := [2]

/-- A caller with six bytes. -/
noncomputable def caller : Query :=
  let usize (n : Nat) : Val := .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩
  ⟨[.ptr ⟨some 1, 0, .isize⟩, usize rows.1, usize rows.2], ⟨[
    { allocId := 1, alignLog2 := 3, mutability := .mut
      bytes := encodeVecHandleV2 profileV2TargetEndian ⟨some 2, 0, .isize⟩ 6 6 ++
        fields.flatMap fun n =>
          (encodeUInt profileV2TargetEndian 8 n).map (.init · none) },
    { allocId := 2, alignLog2 := 0, mutability := .mut
      bytes := List.replicate 6 (.init 0 none) }]⟩⟩

theorem caller_valid : ClaimEntryTb Captured.body_0 caller := by
  have h : ValidEntryArgsTb Captured.body_0 caller :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  -- The claim of a safe function also asks for plain bytes and for plain
  -- pointers in vectors without a buffer.
  first
    | exact h
    | exact ⟨h, by decide +kernel⟩

noncomputable abbrev prog : Program := entryProgForBody Captured.program 0

/-- The execution for this caller ends in undefined behavior. -/
noncomputable def faults : Bool :=
  match initStateTbWith prog {} caller with
  | .ok s =>
    match runStepsLoopTb prog {} 200 s with
    | .fault .undefined => true
    | _ => false
  | .error _ => false

theorem undefined : ¬ WellFormedTbWith prog {} caller := by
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
  let ⟨i, _, hi, _, _, _, _, hwf, _⟩ := h.2.2.2.1 _ (.head _)
  match i, hi with
  | 0, hi =>
    cases hi
    exact undefined (hwf caller caller_valid fun _ => True.intro).left
  | _ + 1, hi => cases hi

theorem verify : Expected.claim := claim_is_false

end Proof
