-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Extraction
import HorizonProof
import CommitProof

namespace MVCC.Isolation.Driver
open Reclaim

theorem collected (hi p : Nat) (rs : List Row) :
    p ∈ collect hi rs ↔ ∃ k, Appears rs k p ∧ k.id < hi := by
  induction rs with
  | nil => simp [collect, Appears]
  | cons r rs ih =>
    constructor
    · intro h
      have later : p ∈ collect hi rs → ∃ k, Appears (r :: rs) k p ∧ k.id < hi := by
        intro tail
        let ⟨k, ⟨t, mem, key, found⟩, low⟩ := ih.mp tail
        exact ⟨k, ⟨t, .tail _ mem, key, found⟩, low⟩
      rw [collect] at h
      split at h
      · rename_i low
        cases List.mem_append.mp h with
        | inl has => exact ⟨r.key, ⟨r, .head _, rfl, has⟩, low⟩
        | inr has => exact later has
      · exact later h
    · rintro ⟨k, ⟨t, mem, rfl, found⟩, low⟩
      rw [collect]
      cases mem with
      | head => rw [ite_eq_left low]; exact List.mem_append.mpr (.inl found)
      | tail _ h =>
        have tail := ih.mpr ⟨t.key, ⟨t, h, rfl, found⟩, low⟩
        split
        · exact List.mem_append.mpr (.inr tail)
        · exact tail

theorem dueAt (w : Window) (purge id : Nat) :
    id < high w (.after purge) ↔
      Allows w.pins (w.latest + 1) id ∧ (purge ≠ sentinel → id ≤ purge) := by
  simp only [high]
  split
  · rename_i same
    exact ⟨fun h => ⟨(cutoff _ _ _).mp h, fun ne => False.elim (ne same)⟩,
      fun h => (cutoff _ _ _).mpr h.1⟩
  · rename_i ne
    rw [Nat.lt_min, Nat.lt_succ_iff, cutoff]
    exact ⟨fun h => ⟨h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2 ne⟩⟩

theorem scanLaw : ScanLaw := by
  intro w purge d rows exactRows xs
  have membership : ∀ p, p ∈ xs ↔ Due w purge d p := by
    intro p
    rw [show xs = collect _ _ from rfl, collected]
    constructor
    · rintro ⟨k, found, low⟩
      let ⟨a, entry, data, retired⟩ := (exactRows k p).mp found
      exact ⟨a, k, entry, data, retired, (dueAt _ _ _).mp low⟩
    · rintro ⟨a, k, entry, data, retired, eligible⟩
      exact ⟨k, (exactRows k p).mpr ⟨a, entry, data, retired⟩, (dueAt _ _ _).mpr eligible⟩
  have needed : xs ≠ [] ↔ Needs w purge d := by
    constructor
    · intro ne
      cases h : xs with
      | nil => exact False.elim (ne h)
      | cons p ps => exact ⟨p, (membership p).mp (by rw [h]; exact .head _)⟩
    · rintro ⟨p, due⟩ eq
      have m := (membership p).mpr due
      rw [eq] at m
      cases m
  refine ⟨decoded _ _, membership, needed, CommitCode.extraCommit.2.1 xs, ?_⟩
  intro job
  rw [← needed]
  cases xs with
  | nil => exact ⟨fun _ h => h rfl, fun _ => rfl⟩
  | cons p ps =>
    exact ⟨fun h => (by cases h), fun h => False.elim (h (by intro e; cases e))⟩

end MVCC.Isolation.Driver
