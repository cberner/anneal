-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BitmapSearch

namespace MVCC.BitmapSearch.Client
open BitmapOps

-- A hit above the first word cannot be discarded by treating a
-- truncated tree or a failed unwrap as ordinary exhaustion.
def leaf : Plane := fun q i => !decide (q = 1 ∧ (i = 7 ∨ i = 11))
def upper : Plane := fun q i => !decide (q = 0 ∧ i = 1)
def full : Plane := fun _ _ => true

theorem located : search leaf [upper] = some 71 := rfl
theorem shorter : ¬Packed leaf [] := fun ok =>
  (by decide : ¬71 < 64) (ok 71 rfl)

theorem stale (law : Law) : ¬Packed leaf [full] ∧ ¬Packed full [upper] := by
  constructor
  · intro ok
    have busy := (law _ _ ok).2.2.2.1.mp rfl 71
    cases busy
  · intro ok
    have empty := (law _ _ ok).2.2.1.mp rfl
    cases empty

theorem invert {b : Bool} (h : (!b) = false) : b = true := by
  cases b <;> first | rfl | cases h

theorem nextWord (i : Nat) : atBit upper i = false ↔ i = 1 := by
  refine ⟨?_, fun eq => by cases eq; rfl⟩
  intro h
  have indices : i / 64 = 0 ∧ i % 64 = 1 := of_decide_eq_true (invert h)
  have restore := Nat.div_add_mod i 64
  rw [indices.1, indices.2] at restore
  exact restore.symm

theorem packed : Packed leaf [upper] := by
  refine ⟨?_, fun i free => by rw [(nextWord i).mp free]; decide⟩
  intro i
  rw [nextWord]
  refine ⟨fun h => by cases h; exact ⟨71, rfl, rfl⟩, ?_⟩
  rintro ⟨j, group, free⟩
  have info : j / 64 = 1 ∧ (j % 64 = 7 ∨ j % 64 = 11) :=
    of_decide_eq_true (invert free)
  exact group.symm.trans info.1

end MVCC.BitmapSearch.Client
