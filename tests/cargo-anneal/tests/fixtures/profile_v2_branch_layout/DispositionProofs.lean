-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DispositionSpec
import PageSequence

namespace PageLog
open Spec BuilderBudget

variable {c : Config} {d : Directory} {s : Store} {p q : Page} {xs : List Entry}
  {page : Bytes}
open LeafErase

theorem removedSum (ds : List Removal) :
    removedBytes ds = total Removal.key ds + total Removal.value ds := by
  induction ds with
  | nil => rfl
  | cons r rs ih =>
    rw [removedBytes, ih, Nat.add_comm r.value.len, Nat.add_add_add_comm]
    rfl

theorem copyLeaf (valid : leaf c s p xs) (fresh : Fresh d q)
    (allocation : Buffer c q page (leafSize c xs)) :
    Ready c d q (.buildLeaf page xs) := by
  let ⟨ne, count, order, key, value, _⟩ := valid
  have width {w : Option Nat} {i : Nat} {ys : List Bytes}
      (column : fitsColumn w i ys) : Width w ys := by
    intro x mem n eq
    subst w
    exact column x mem
  refine ⟨fresh, allocation, ne, Nat.le_of_lt_succ count, order, width key,
    width value, ?_, ?_⟩
  · intro var
    rw [var] at key
    exact key
  · intro var
    rw [var] at value
    rw [← end_eq]
    exact value

theorem choose (c : Config) (ys : List Entry) :
    let choice := disposition c ys.length (payload ys)
    (choice = .delete ↔ ys.length = 0) ∧
    (choice = .merge ↔ ys ≠ [] ∧ leafSize c ys < Nat.div c.pageSize 3) := by
  unfold disposition
  cases Nat.eq_zero_or_pos ys.length with
  | inl zero =>
    rw [ite_eq_left zero]
    refine ⟨⟨fun _ => zero, fun _ => rfl⟩, ⟨(fun h => nomatch h), ?_⟩⟩
    intro h
    exact False.elim (h.1 (List.eq_nil_of_length_eq_zero zero))
  | inr pos =>
    have nonzero := Nat.ne_of_gt pos
    have live := List.length_pos_iff.mp pos
    rw [ite_eq_right nonzero]
    cases Nat.lt_or_ge (keyStart c ys.length + payload ys) (Nat.div c.pageSize 3) with
    | inl below =>
      rw [ite_eq_left below]
      exact ⟨⟨(fun h => nomatch h), fun h => False.elim (nonzero h)⟩,
        ⟨fun _ => ⟨live, below⟩, fun _ => rfl⟩⟩
    | inr full =>
      rw [ite_eq_right (Nat.not_lt_of_ge full)]
      exact ⟨⟨(fun h => nomatch h), fun h => False.elim (nonzero h)⟩,
        ⟨(fun h => nomatch h), fun h => False.elim (Nat.not_lt_of_ge full h.2)⟩⟩

-- A controller proof can use the same page log it has already
-- validated. Avoid pulling a second copy of the log proof into
-- an export that takes the checked page semantics as a premise.
theorem deleteWith (pages : Law) : DeleteLaw := by
  intro c d s p xs page ids one support free base entry saved ne legal single
  have valid : leaf c s p xs := base _ _ entry
  let ⟨count, _, size, _⟩ := LeafEdit.positions valid saved
  let ⟨length, retained, removed, kept⟩ := retained_after_removals legal c
  have contained : payload xs ≤ page.length :=
    Nat.le_trans (Nat.le_add_left _ _) size
  let ys := survivors ids 0 xs
  let ⟨drop, join⟩ := choose c ys
  have empty : ys.length = 0 ↔ ids.length = xs.length := by
    rw [← retained, Nat.sub_eq_zero_iff_le]
    exact ⟨fun h => Nat.le_antisymm length h, fun h => Nat.le_of_eq h.symm⟩
  rw [count, pairBytes valid saved, collected valid saved legal.2, removedSum]
  refine ⟨length, removed, contained, retained, kept, ?_⟩
  rw [retained, kept]
  refine ⟨drop.trans empty, join, ⟨_, entry⟩, ?_⟩
  intro rebuildOnly
  have fewer : ids.length < xs.length :=
    Nat.lt_of_le_of_ne length (fun h => by
      have z := drop.mpr (empty.mpr h)
      rw [rebuildOnly] at z
      cases z)
  have ready : Ready c d p (.erase xs ids one) :=
    ⟨entry, ne, legal, fewer, single⟩
  let r : Request := ⟨p, .erase xs ids one⟩
  let ⟨checked, db, run, present, _, reader, _⟩ :=
    pages c d s [r] support free base ⟨ready, trivial⟩
  have stored : final d [r] p = some (.leaf ys) := here _ _ _
  exact ⟨ready, ⟨db, run, checked.1, reader _ _ stored,
    fun singleLaw bulkLaw => linkRemoval singleLaw bulkLaw checked.1⟩,
    fun _ _ => copyLeaf (present _ _ stored)⟩

theorem deleteLaw : DeleteLaw := deleteWith law

end PageLog
