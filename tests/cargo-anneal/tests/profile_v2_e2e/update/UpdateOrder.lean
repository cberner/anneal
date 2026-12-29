-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UpdateWalk

namespace Update
open Spec

variable {c : Config} {cmp : Compare} {k v : Bytes}
  {l r : List Entry}

-- For an insertion we know the split from the physical operation.
-- Ordering of the resulting rows rules out an old occurrence at
-- either end of that split, even across a leaf boundary.
theorem add (ord : KeyOrder c cmp)
    (sorted : ordered c (l ++ (k, v) :: r)) :
    lookup k (l ++ r) = none ∧
    edit cmp k (some v) (l ++ r) = l ++ (k, v) :: r := by
  have left : ∀ e, e ∈ l → c.lt e.1 k :=
    fun _ he => MapProof.across sorted he (.head _)
  have right : ∀ e, e ∈ r → c.lt k e.1 :=
    (List.pairwise_cons.mp
      (List.Pairwise.sublist (List.sublist_append_right _ _) sorted)).1
  constructor
  · apply MapProof.lookup_miss
    intro w hw
    cases List.mem_append.mp hw with
    | inl h => exact MapProof.irrefl ord k (left _ h)
    | inr h => exact MapProof.irrefl ord k (right _ h)
  · rw [MapProof.edit_after ord left]
    have atGap := MapProof.edit_before ord right (some v) []
    rw [List.nil_append] at atGap
    rw [atGap]
    rfl

-- A single argument handles replacement, including equal-length
-- writes to the same page, and removal with or without redistribution.
theorem atKey (ord : KeyOrder c cmp)
    (sorted : ordered c (l ++ (k, v) :: r)) (value : Option Bytes) :
    lookup k (l ++ (k, v) :: r) = some v ∧
    edit cmp k value (l ++ (k, v) :: r) = l ++ changeValue k value r := by
  let t : View := ⟨⟨0, 0, 0⟩, [], l ++ (k, v) :: r⟩
  have left : ∀ e, e ∈ l → c.lt e.1 k :=
    fun _ he => MapProof.across sorted he (.head _)
  refine ⟨((MapProof.find ord (t := t) sorted k).1 v).mpr
    (List.mem_append_right _ (.head _)), ?_⟩
  rw [MapProof.edit_after ord left, edit, (ord.equal k k).mpr rfl]

theorem noWrite (ord : KeyOrder c cmp)
    {xs : List Entry} (miss : lookup k xs = none) :
    edit cmp k none xs = xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    cases e with
    | mk q v =>
      rw [lookup] at miss
      have ne : k ≠ q := by
        intro same
        rw [ite_eq_left same] at miss
        cases miss
      rw [ite_eq_right ne] at miss
      rw [edit]
      cases test : cmp k q with
      | less => rfl
      | equal => exact False.elim (ne ((ord.equal _ _).mp test))
      | greater => exact congrArg (List.cons (q, v)) (ih miss)

end Update
