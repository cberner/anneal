-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WrapperCheckSpec
import EditFrame

namespace EditCheck
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Update Update.Machine
open Caller.WrapperStore

variable {σ : Type} {e : Engine σ} {a : Layout σ}
    {x y : σ} {s u : Regs} {v : Data} {t : Case σ}
    {l : Call.Layer} {pc dst : Nat} {due : Bool}

private theorem assignedOk {ops} (h : assigned e a y v ops x s = true) :
    Assigned e a y v ops x s := by
  induction ops generalizing x s with
  | nil => cases h
  | cons op tail ih =>
    rw [assigned] at h
    split at h
    · rename_i tick
      split at h
      · simp only [Bool.and_eq_true] at h
        exact .write (matched h.1.1) tick (matched h.1.2) (consistent h.2)
      · split at h
        · rename_i step
          exact .next step tick (ih h)
        · cases h
    · cases h

theorem acrossOk (h : checkAcross t l pc x s y u due = true) (off : due = false) :
    Across t.e t.view.abi l.body pc x s y u := by
  subst due
  unfold checkAcross at h
  rw [Bool.false_or, Bool.and_eq_true, Bool.and_eq_true] at h
  refine ⟨consistent h.1.1, consistent h.1.2, ?_⟩
  intro v value
  have valid := h.2
  rw [value] at valid
  dsimp only at valid
  split at valid
  · rename_i old
    exact .inl ⟨matched old, consistent valid⟩
  · split at valid
    · rename_i code
      exact .inr ⟨_, code, assignedOk valid⟩
    · cases valid

theorem destOk (h : destination u dst = true) : Destination u dst :=
  of_decide_eq_true h

end EditCheck
