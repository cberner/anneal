-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BitmapSearchClient
import BitmapProof

namespace MVCC.BitmapSearch
open BitmapOps

variable {a p : Plane} {ps : List Plane}

theorem join (a p : Plane) (ps : List Plane) (i : Nat) :
    descend a i (ps ++ [p]) = (descend p i ps).bind (fromWord a) := by
  induction ps generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, descend, descend]
    cases fromWord x i with
    | some k => exact ih k
    | none => rfl

theorem equivalent (a : Plane) (ps : List Plane) :
    search a ps = descend a 0 ps.reverse := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih => rw [List.reverse_cons, join, search, ih]

-- Starting anywhere in the word, the run of ones cannot skip a
-- zero. This bounds the selected index by every free bit.
theorem stop (w : Word) (k i n : Nat) (start : i ≤ k) (within : k < i + n)
    (free : w k = false) : trailing w i n ≤ k := by
  induction n generalizing i with
  | zero => exact False.elim (Nat.not_lt_of_ge start within)
  | succ n ih =>
    rw [trailing]
    cases hit : w i with
    | false => exact start
    | true =>
      have next : i < k := Nat.lt_of_le_of_ne start (by
        intro eq
        rw [eq, free] at hit
        cases hit)
      exact ih (i + 1) next (by rw [Nat.add_right_comm i 1 n]; exact within)

theorem earlier {q i : Nat} (same : i / 64 = q) (free : atBit a i = false) :
    ∃ j, fromWord a q = some j ∧ j ≤ i := by
  subst q
  have fits : i % 64 < 64 := Nat.mod_lt _ (by decide)
  have lt := stop (a (i / 64)) (i % 64) 0 64 (Nat.zero_le _) fits free
  refine ⟨_, ?_, Nat.le_trans (Nat.add_le_add_left lt (i / 64 * 64))
    (Nat.le_of_eq (by rw [Nat.mul_comm, Nat.div_add_mod]))⟩
  dsimp only [fromWord]
  rw [below _ (Nat.lt_of_le_of_lt lt fits)]
  rfl

theorem firstFree (ok : Packed a ps) {i} (free : atBit a i = false) :
    ∃ j, search a ps = some j ∧ j ≤ i := by
  induction ps generalizing a i with
  | nil => exact earlier (Nat.div_eq_of_lt (ok i free)) free
  | cons p ps ih =>
    obtain ⟨summary, valid⟩ := ok
    obtain ⟨q, next, le⟩ := ih valid ((summary _).mpr ⟨i, rfl, free⟩)
    rw [search, next]
    rcases Nat.eq_or_lt_of_le le with same | lt
    · exact earlier same.symm free
    · have rootHit := leafHit p ps.reverse 0 q ((equivalent p ps).symm.trans next)
      obtain ⟨k, group, found⟩ := (summary q).mp rootHit
      obtain ⟨j, hit, before⟩ := earlier group found
      have high : k / 64 < i / 64 := group.symm ▸ lt
      have strict := (Nat.div_lt_iff_lt_mul (by decide : 0 < 64)).mp high
      exact ⟨j, hit, Nat.le_trans before (Nat.le_trans (Nat.le_of_lt strict)
        (Nat.div_mul_le_self i 64))⟩

theorem reached (ok : Packed a ps) :
    Checked a ps (search a ps) ∧ (search a ps = none ↔ fromWord (root a ps) 0 = none) := by
  induction ps generalizing a with
  | nil => exact ⟨.first _, Iff.rfl⟩
  | cons p ps ih =>
    obtain ⟨summary, valid⟩ := ok
    obtain ⟨steps, past⟩ := ih valid
    rw [search, root, ← past]
    cases e : search p ps with
    | none =>
      rw [e] at steps
      exact ⟨.none steps, Iff.rfl⟩
    | some q =>
      have free := leafHit p ps.reverse 0 q ((equivalent p ps).symm.trans e)
      obtain ⟨k, group, found⟩ := (summary q).mp free
      obtain ⟨j, hit, _⟩ := earlier group found
      rw [e] at steps
      rw [Option.bind_some, hit]
      exact ⟨.step steps hit, ⟨(fun h => by cases h), fun h => by cases h⟩⟩

theorem law : Law := by
  intro a ps valid
  have exactSearch := equivalent a ps
  have calls := reached valid
  have free : ∀ j, search a ps = some j → atBit a j = false :=
    fun j selected => leafHit a ps.reverse 0 j (exactSearch.symm.trans selected)
  refine ⟨exactSearch, calls.1, calls.2, ⟨?_, ?_⟩, ?_⟩
  · intro miss i
    cases used : atBit a i with
    | true => rfl
    | false =>
      obtain ⟨_, hit, _⟩ := firstFree valid used
      cases miss.symm.trans hit
  · intro busy
    cases e : search a ps with
    | none => rfl
    | some j => cases (busy j).symm.trans (free j e)
  · intro j
    have least : ∀ k, search a ps = some k → ∀ i, atBit a i = false → k ≤ i := by
      intro k hit i openBit
      obtain ⟨_, index, le⟩ := firstFree valid openBit
      cases Option.some.inj (hit.symm.trans index)
      exact le
    refine ⟨fun hit => ⟨free j hit, least j hit⟩, ?_⟩
    intro min
    obtain ⟨k, hit, before⟩ := firstFree valid min.1
    rw [hit, Nat.le_antisymm before (min.2 k (free k hit))]

end MVCC.BitmapSearch
