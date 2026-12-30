-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ExtendGridClient
import RollbackOpsProof

namespace MVCC.ExtendGrid
open Pages FileGrowth BitmapOps BitmapPool
open RollbackOps (contains)

variable {f : Format} {s : Store} {a b c : Grid} {p q : M1.Page}
variable {r i n m : Nat}

theorem ordered {u v : Nat} (across : r < u) (endAt : i ≤ f.capacity) :
    address f r i ≤ address f u v := by
  have le := Nat.mul_le_mul_right f.capacity across
  rw [Nat.succ_mul] at le
  exact Nat.le_trans (Nat.add_le_add_left endAt _)
    (Nat.le_trans le (Nat.le_add_right _ _))

theorem covered (bound : p.stop ≤ f.capacity) (ok : i < f.capacity) :
    contains p r i ↔ first f p ≤ address f r i ∧ address f r i < last f p := by
  constructor
  · rintro ⟨rfl, start, finish⟩
    exact ⟨Nat.add_le_add_left start _, Nat.add_lt_add_left finish _⟩
  · rintro ⟨lower, upper⟩
    rcases Nat.lt_trichotomy p.region r with lt | same | gt
    · exact False.elim (Nat.not_le_of_lt upper (ordered lt bound))
    · subst r
      exact ⟨rfl, Nat.le_of_add_le_add_left lower, Nat.lt_of_add_lt_add_left upper⟩
    · have hi : address f r i < address f r f.capacity := Nat.add_lt_add_left ok _
      exact False.elim (Nat.not_le_of_lt (Nat.lt_of_lt_of_le hi
        (ordered gt (Nat.le_refl _))) lower)

theorem prefixFree (old : Below f a n) (hit : available a r i) :
    i < f.capacity ∧ address f r i < n := by
  obtain ⟨p, free, rfl, _, hi⟩ := hit
  have bound := old p free
  exact ⟨Nat.lt_of_lt_of_le hi bound.1,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) bound.2⟩

theorem bounded (all : ∀ r i, available a r i → i < f.capacity ∧ address f r i < n) :
    Below f a n := by
  intro p free
  have pos := Pages.positive p
  have pred : p.stop - 1 + 1 = p.stop :=
    Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) pos)
  have here : contains p p.region (p.stop - 1) :=
    ⟨rfl, Nat.le_sub_of_add_le pos, Nat.le_of_eq pred⟩
  have limit := all _ _ ⟨p, free, here⟩
  have localEnd : p.stop ≤ f.capacity := Nat.le_trans (Nat.le_of_eq pred.symm) limit.1
  have globalEnd := limit.2
  change p.region * f.capacity + (p.stop - 1) + 1 ≤ n at globalEnd
  rw [Nat.add_assoc, pred] at globalEnd
  exact ⟨localEnd, globalEnd⟩

theorem remains (before : Below f a (first f p)) (bound : p.stop ≤ f.capacity)
    (give : Give a p b) : Below f b (last f p) := by
  apply bounded
  intro r i free
  cases (RollbackOps.SpaceProof.release give).mp free with
  | inl old =>
    have still := prefixFree before old
    exact ⟨still.1, Nat.lt_trans still.2 (Nat.add_lt_add_left (Pages.positive p) _)⟩
  | inr here =>
    obtain ⟨rfl, _, hi⟩ := here
    exact ⟨Nat.lt_of_lt_of_le hi bound, Nat.add_lt_add_left hi _⟩

theorem stopAt (same : q.region = p.region) (le : last f q ≤ first f p) :
    q.stop ≤ p.start := by
  rw [last, address, same] at le
  exact Nat.le_of_add_le_add_left le

theorem extendsAt (held : Held f s n) (free : Below f a (first f p))
    (step : n ≤ first f p) : Extends s a [] p := by
  refine ⟨p.start, Nat.le_refl _, ?_, ?_⟩
  · intro k live same
    exact stopAt same (Nat.le_trans (held k live) step)
  · rintro q (openBit | empty) same
    · exact stopAt same (free _ openBit).2
    · cases empty

def Filled (f : Format) (a : Grid) (n : Nat) (b : Grid) (m : Nat) :=
  ∀ r i, i < f.capacity → (available b r i ↔ available a r i ∨
    (n ≤ address f r i ∧ address f r i < m))

theorem fill (start : n ≤ first f p) (past : Filled f a n b (first f p))
    (bound : p.stop ≤ f.capacity) (give : Give b p c) : Filled f a n c (last f p) := by
  intro r i ok
  have added : available c r i ↔ available b r i ∨ contains p r i :=
    RollbackOps.SpaceProof.release give
  have more : first f p < last f p := Nat.add_lt_add_left (Pages.positive p) _
  rw [added, past r i ok, covered bound ok, or_assoc]
  constructor
  · rintro (old | (⟨lo, hi⟩ | ⟨lo, hi⟩))
    · exact .inl old
    · exact .inr ⟨lo, Nat.lt_trans hi more⟩
    · exact .inr ⟨Nat.le_trans start lo, hi⟩
  · rintro (old | ⟨lo, hi⟩)
    · exact .inl old
    · cases Nat.lt_or_ge (address f r i) (first f p) with
      | inl before => exact .inr (.inl ⟨lo, before⟩)
      | inr after => exact .inr (.inr ⟨after, hi⟩)

theorem applySteps (held : Held f s n) (free : Below f a n) (steps : Steps f a n b m) :
    n ≤ m ∧ Reservation.Grow s a (decide (n < m)) b ∧ Below f b m ∧
      Filled f a n b m := by
  induction steps with
  | start =>
    rw [decide_eq_false (Nat.lt_irrefl n)]
    refine ⟨Nat.le_refl _, .same, free, ?_⟩
    intro r i _
    exact ⟨Or.inl, fun h =>
      h.resolve_right (fun z => Nat.not_le_of_lt z.2 z.1)⟩
  | @add b c p _ bound give ih =>
    obtain ⟨start, grow, prior, packed⟩ := ih
    have strict : n < last f p := Nat.lt_of_le_of_lt start
      (Nat.add_lt_add_left (Pages.positive p) _)
    rw [decide_eq_true strict]
    exact ⟨Nat.le_of_lt strict, .more grow (extendsAt held prior start) give,
      remains prior bound give, fill start packed bound give⟩

theorem law : Law := by
  intro f s a n b m held free steps lt
  obtain ⟨_, grow, bound, packed⟩ := applySteps held free steps
  rw [decide_eq_true lt] at grow
  exact ⟨grow, bound, packed⟩

end MVCC.ExtendGrid
