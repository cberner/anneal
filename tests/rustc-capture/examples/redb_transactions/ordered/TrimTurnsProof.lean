-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TrimCalculate

namespace MVCC.TrimTurns
open Flow MirView TypedCalls TypedSteps WorkerLoop MirEvidenceTrimMir

variable {s : MirView.State} {jobs : List Event} {ds : List Nat} {flag : Bool}
  {small : Bool} {c : Calc}

theorem reduction (head : entering flag (test small c ds) jobs s) :
    ∃ z, Steps body_shrink s z ∧ applying flag c ds (jobs ++ (read ++ compare c)) z := by
  rw [← List.append_assoc]
  exact ⟨_, (count _ s 10).trans (count _ _ (amount c)), calculated (checked head)⟩

theorem unchanged (head : applying flag c [1] jobs s) : Finish s jobs flag := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, regs, _, past⟩ := head
    rw [← regs.same]
    exact returned 4 rfl rfl past
  | _ => cases head

theorem one (head : applying flag c [0, 1, 0] jobs s) :
    Finish s (jobs ++ resize c) true := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, regs, _, past⟩ := head
    rw [← regs.same]
    exact returned 12 rfl rfl (past.more rfl)
  | _ => cases head

theorem nextRegion (head : applying flag c (0 :: 1 :: 1 :: ds) jobs s) :
    entering true ds (jobs ++ resize c) (blocks body_shrink 10 s) := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, regs, seen, past⟩ := head
    rw [← regs.same]
    exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, trivial⟩, seen, past.more rfl⟩
  | _ => cases head

-- A repeated turn retains the changes to the header and the
-- accumulator, even if the last read finds no more space.
theorem run (turn : Loop) (head : entering flag (path turn) jobs s) :
    Finish s (jobs ++ actions turn) (shrunk turn || flag) := by
  induction turn generalizing s jobs flag with
  | empty => exact noFree head
  | scarce => exact tooFew head
  | zero small c =>
    obtain ⟨z, first, step⟩ := reduction (small := small) (c := c) (ds := [1]) head
    exact earlier first (unchanged step)
  | done small c =>
    obtain ⟨z, first, step⟩ := reduction (small := small) (c := c) (ds := [0, 1, 0]) head
    have done := one step
    rw [List.append_assoc jobs] at done
    exact earlier first done
  | more small c rest ih =>
    obtain ⟨z, first, step⟩ := reduction (small := small) (c := c)
      (ds := 0 :: 1 :: 1 :: path rest) head
    have done := ih (nextRegion step)
    rw [Bool.or_true, List.append_assoc jobs, List.append_assoc jobs] at done
    exact earlier (first.trans (count _ _ 10)) done

theorem law : Law := by
  intro turn
  have full := run turn (beginAt _)
  rw [Bool.or_false] at full
  obtain ⟨t, ran, seen⟩ := earlier (count _ _ 1) full
  have used := (iffUses _ _ _).mp ran
  refine ⟨⟨t, used⟩, ?_⟩
  intro u other
  cases ((TypedSteps.law _).2 _).2 t u used other
  exact seen

end MVCC.TrimTurns
