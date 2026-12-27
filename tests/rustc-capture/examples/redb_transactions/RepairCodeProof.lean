-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RepairCode
import QueueCodeProof

namespace MVCC.RepairCode

theorem getter : Getter := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
  intro ds path
  rcases path with h | h | h <;> subst ds <;> rfl

theorem errors : Errors := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem reset (n : Nat) : Reset n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ _ ih => exact ⟨rfl, rfl, ih⟩

theorem written (pages : List Nat) : Written pages := by
  cases pages with
  | nil => rfl
  | cons p ps => exact QueueCode.system.2.2.1 (p :: ps)

theorem attempts (last : List Nat) (rs : List Retry) : Attempts last rs := by
  induction rs with
  | nil => exact ⟨written _, rfl⟩
  | cons r _ ih => exact ⟨written _, rfl, rfl, reset r.removed, ih⟩

theorem law : Law := ⟨getter, errors, rfl, rfl, attempts⟩

end MVCC.RepairCode
