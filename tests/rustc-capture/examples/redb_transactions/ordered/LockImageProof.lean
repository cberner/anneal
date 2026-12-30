-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LockImageClient
import LockRunProof
import DeviceImageProof

namespace MVCC.LockImage
open LockRun DeviceImage TypedCalls

variable {M : Type} {i : Invocation M} {n k : Nat} {j : Job}

theorem room (started : Started i j n k) : n + k < 18446744073709551615 := by
  by_cases cap : 18446744073709551615 ≤ n + k
  · have blocked (inc : j = .acquire ∨ j = .compensate) : False := by
      have seen := (image started.run).replay _ (Nat.le_add_right i.input.blocks.length 3)
      have high : overflow n k j = true := by
        rcases inc with rfl | rfl <;> exact decide_eq_true cap
      rw [high, LockRun.Client.rejected j n k _ inc] at seen
      cases seen
    cases j with
    | acquire => exact False.elim (blocked (.inl rfl))
    | compensate => exact False.elim (blocked (.inr rfl))
    | release => exact started.initial rfl
  exact Nat.lt_of_not_ge cap

theorem clear (j : Job) (small : n + k < 18446744073709551615) :
    overflow n k j = false := by
  cases j with
  | release => rfl
  | _ => exact decide_eq_false (Nat.not_le_of_lt small)

theorem available (ok : Job.possible n j) (small : n + k < 18446744073709551615) :
    ∃ x : Invocation Memory, Started x j n k := by
  have passed := LockRun.Client.executed j n k ok
  cases h : execute j n k with
  | none => rw [h] at passed; cases passed
  | some pair =>
    obtain ⟨vs, s⟩ := pair
    refine ⟨⟨input j n k vs s, tracked State⟩, fun _ => small, ?_⟩
    rw [clear j small]
    exact DeviceImage.law.2 _ _ (device j false) State.own ReadCode.effect _ _ _ _ _ h

theorem matchCall (started : Started i j n k) (ok : Job.possible n j)
    {t : Call} (use : Uses j.body (j.path n) t) : Bound i j n k t := by
  have small := room started
  have actual := image started.run
  rw [clear j small] at actual
  obtain ⟨⟨vs, s, saved⟩, counted⟩ := LockRun.observed (k := k) ok use
  obtain ⟨same, last⟩ := saved.only _ _ actual.projected
  have ds := (congrArg ControllerPath.decisions same).trans saved.choices
  obtain ⟨_, link⟩ := LockRun.links j
  have checked := (TypedPath.law _ _ _ link _ _ started.run.admitted).2.1 t (ds.symm ▸ use)
  have low : full n k = false := decide_eq_false (Nat.not_le_of_lt small)
  refine ⟨small, checked, ?_, ⟨vs, s, saved, ?_⟩, (congrArg report last).trans saved.result,
    counted⟩
  · rw [low]; exact actual
  · rw [low]; exact saved.raw

theorem law : Law := by
  intro j n k ok
  refine ⟨⟨fun ⟨_, start⟩ => room start, available ok⟩, ?_⟩
  intro M i start
  obtain ⟨_, used⟩ := (LockRun.law.1 j n k ok).1
  exact ⟨⟨_, matchCall start ok used⟩, fun _ => matchCall start ok⟩

end MVCC.LockImage
