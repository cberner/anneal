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
A caller for which a wrong variant of the kernel accesses bytes past the end of
the slice, so that no proof of the claim exists.

The theorem `verify` below is wrong. `cargo anneal verify` checks everything
before it, and must then fail.
-/

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Anneal.MirWp

-- The kernel uses raw pointers. So the claims are about runs that end with the
-- check of `tbEndRun` (`ofRunsTb`).
attribute [local instance] watchedRuns

/-- A caller with an allocation of two bytes. The first is the scalar, and the
second is the slice. -/
noncomputable def caller : Query :=
  ⟨[.slicePtr ⟨some 1, 1, .isize⟩ 1, .ptr ⟨some 1, 0, .isize⟩], ⟨[
    { allocId := 1, alignLog2 := 0, mutability := .mut
      bytes := [.init 0 none, .init 0 none] }]⟩⟩

theorem caller_valid : ValidEntryArgsTb Captured.body_0 caller :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    rfl⟩

theorem caller_plain : Spec.plainArgs caller :=
  ⟨_, _, _, rfl, fun _ _ h hf => by cases h; cases hf; rfl,
    fun _ _ h hf => by cases h; cases hf; rfl⟩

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
  let ⟨i, _, hi, _, hid, _, _, hwf, _⟩ := h.2.2.2.1 _ (.head _)
  match i, hi with
  | 0, hi =>
    cases hi
    exact undefined (hwf caller caller_valid fun _ => caller_plain).left
  | 1, hi => cases hi; exact absurd hid (by decide)
  | _ + 2, hi => cases hi

theorem verify : Expected.claim := claim_is_false

end Proof
