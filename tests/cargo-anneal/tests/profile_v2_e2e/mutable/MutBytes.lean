-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutPushSpec
import MutBatch
import GapOrder

namespace MutCursor
open Spec

variable {a : Profile} {i : Image} {h : Home} {desc : Bool} {xs : List Entry}

-- The fixture's map and flatMap membership proofs avoid Quot.sound.
private theorem tree_types {n : Nat} {db : Store} {t : View}
    (tree : WellFormedTree a.cfg db n t) : ∀ e, e ∈ t.rows → Typed a e := by
  induction n generalizing t with
  | zero =>
    intro e mem
    obtain ⟨keys, values, _⟩ := tree.2.2.2.2
    rw [a.types.1] at keys
    rw [a.types.2] at values
    constructor
    · intro fixed
      rw [fixed] at keys
      exact keys _ (TreeFlow.SpliceRun.member Prod.fst mem)
    · intro fixed
      rw [fixed] at values
      exact values _ (TreeFlow.SpliceRun.member Prod.snd mem)
  | succ n ih =>
    intro e mem
    obtain ⟨vs, _, _, _, _, rows, _, _, children⟩ := tree
    rw [rows, contents] at mem
    obtain ⟨v, inside, row⟩ := Tree.member.mp mem
    exact ih (children v inside) e row

theorem Valid.encoded (valid : Valid a i) : ∀ e, e ∈ i.rows → Typed a e := by
  rcases i with ⟨db, n, _ | t⟩
  · intro _ mem
    cases mem
  · exact tree_types valid.1

theorem Anchored.window (anchor : Anchored a i h) (valid : Valid a i) (desc : Bool) :
    Window a i h desc [] := by
  have eq : (h.live desc []).rows = i.rows := by
    rw [Home.rows, List.append_nil, anchor.gap.rows]
  exact ⟨valid, anchor, eq.symm ▸ valid.ordered, eq.symm ▸ valid.encoded, .inl rfl⟩

theorem size_append (xs ys : List Entry) : size (xs ++ ys) = size xs + size ys := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons e more ih =>
    rw [List.cons_append, size, size, ih, Nat.add_assoc _ (size more) (size ys)]

-- Every nonempty key spends at least one byte. An empty key can
-- occur only once, even if its value is also empty.
private theorem paid (keys : ∀ e, e ∈ xs → e.1 ≠ []) : xs.length ≤ size xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons e tail ih =>
    have pos : 0 < e.1.length := List.length_pos_iff.mpr (keys e (.head _))
    rw [List.length_cons, Nat.add_comm, size]
    exact Nat.add_le_add (Nat.le_trans pos (Nat.le_add_right _ _))
      (ih fun x hx => keys x (.tail _ hx))

private theorem count (a : Profile) (asc : ordered a.cfg xs) : xs.length ≤ size xs + 1 := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons e tail ih =>
    obtain ⟨first, sorted⟩ := List.pairwise_cons.mp asc
    rw [List.length_cons, size]
    by_cases empty : e.1 = []
    · have tailPaid : tail.length ≤ size tail := by
        apply paid
        intro x mem eq
        have less := first x mem
        rw [empty, eq] at less
        exact MapProof.irrefl a.order _ less
      exact Nat.add_le_add_right (Nat.le_trans tailPaid (Nat.le_add_left _ _)) _
    · have pos := List.length_pos_iff.mpr empty
      apply Nat.add_le_add_right
      rw [Nat.add_comm]
      exact Nat.le_trans (ih sorted) (Nat.add_le_add_left
        (Nat.le_trans pos (Nat.le_add_right _ _)) _)

theorem Window.increment (w : Window a i h desc xs) : xs.length + 1 < 2 ^ 64 := by
  cases w.room with
  | inl empty =>
    rw [empty]
    decide
  | inr fits =>
    have asc := w.sorted
    rw [Home.rows] at asc
    have sub := List.sublist_append_right h.front xs
    have orderedRun := List.Pairwise.sublist (sub.trans (List.sublist_append_left _ h.back)) asc
    have small : size xs < threshold := by
      cases desc
      · change size (h.left ++ xs) < threshold at fits
        rw [size_append] at fits
        exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) fits
      · exact fits
    have le := Nat.le_trans (count a orderedRun) small
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right le 1)
      (show threshold + 1 < 2 ^ 64 by decide)

end MutCursor
