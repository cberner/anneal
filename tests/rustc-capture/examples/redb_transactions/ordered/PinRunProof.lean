-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PinRunClient
import TagRunProof
import LockRunProof

namespace MVCC.PinRun
open ReturnCode

variable {n k : Nat} {j : LockRun.Job}

theorem successful (inc : j = .acquire ∨ j = .compensate) :
    Added n k j ↔ LockRun.Job.possible n j ∧ n + k < 18446744073709551615 := by
  constructor
  · rintro ⟨t, checked, _⟩
    obtain ⟨vs, s, observed, run⟩ := checked
    have size := (LockRun.law.2 _ _ _ _ inc ⟨vs, s, observed⟩).mp ⟨vs, s, observed, run⟩
    refine ⟨?_, size⟩
    rcases inc with rfl | rfl
    · trivial
    cases n with
    | zero => rfl
    | succ i =>
      have actual := MirEval.computed observed.raw (Nat.le_add_right vs.length 15)
      have expected := Client.already i k vs.length
      rw [actual, Option.map_some] at expected
      have failed : s.data.reply = some true := congrArg LockRun.Report.reply observed.result
      rw [failed] at expected
      cases expected
  · rintro ⟨possible, size⟩
    obtain ⟨⟨t, used⟩, every⟩ := LockRun.law.1 _ _ k possible
    obtain ⟨seen, frame⟩ := (every _).mp used
    refine ⟨t, (LockRun.law.2 _ _ _ _ inc seen).mpr size, ?_⟩
    rcases inc with rfl | rfl <;> exact frame

theorem counted (n k : Nat) (p : Pin) : Inner n k p ↔ Fits n k p := by
  cases p with
  | lock => exact Iff.rfl
  | add => exact successful (.inr rfl)
  | done => exact (successful (.inl rfl)).trans (and_iff_right trivial)

theorem verified (more p) : (register more p).Proven :=
  TagRun.proved (c := register more p) Links.law.allPublishMir.link_register (Client.checked _ _)

theorem law : Law :=
  ⟨verified, Client.duplicate, fun more n k p t =>
    and_congr ((verified more p).2.1 t).symm (counted n k p)⟩

end MVCC.PinRun
