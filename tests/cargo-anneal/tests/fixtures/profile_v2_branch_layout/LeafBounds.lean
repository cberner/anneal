-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CutBounds
import GreedyBounds
import SpliceLeaves

namespace FillBounds
open Spec Splice

private theorem leaf_tail (c : Config) (raw : List (List Entry))
    (ok : ∀ ys, ys ∈ raw → LeafCount ys) : LeafTail c raw (balance c raw) := by
  induction raw with
  | nil =>
    refine .inl ⟨rfl, ?_⟩
    intro pre a b eq
    cases pre <;> cases eq
  | cons a rest ih =>
    cases rest with
    | nil =>
      refine .inl ⟨rfl, ?_⟩
      intro pre b d eq
      cases pre with
      | nil => cases eq
      | cons p ps => cases ps <;> cases eq
    | cons b tail =>
      cases tail with
      | nil =>
        rw [balance]
        split
        · rename_i sparse
          let ⟨l, x⟩ := ok a (.head _)
          let ⟨r, y⟩ := ok b (.tail _ (.head _))
          have many : 1 < (a ++ b).length := by
            rw [List.length_append]
            exact Nat.add_le_add (List.length_pos_iff.mpr l)
              (List.length_pos_iff.mpr r)
          have room : (a ++ b).length ≤ 131070 := by
            rw [List.length_append]
            exact Nat.add_le_add x y
          exact .inr ⟨[], a, b, _, _, rfl, rfl, sparse, cut c _ many room⟩
        · rename_i fits
          refine .inl ⟨rfl, ?_⟩
          intro pre x y eq
          cases pre with
          | nil => cases eq; exact Nat.le_of_not_lt fits
          | cons p ps =>
            have h := congrArg List.length eq
            rw [List.length_append, List.length_cons] at h
            exact False.elim ((Nat.not_le_of_gt
              (Nat.lt_add_of_pos_left (Nat.succ_pos ps.length) :
                2 < ps.length + 1 + 2)) (Nat.le_of_eq h.symm))
      | cons d tail =>
        rw [balance]
        cases ih (fun ys h => ok ys (.tail _ h)) with
        | inl same =>
          refine .inl ⟨congrArg (a :: ·) same.1, ?_⟩
          intro pre x y eq
          cases pre with
          | nil => cases eq
          | cons p ps =>
            exact same.2 ps x y (List.cons.inj eq).2
        | inr changed =>
          let ⟨pre, u, v, l, r, old, new, small, halves⟩ := changed
          exact .inr ⟨a :: pre, u, v, l, r,
            congrArg (a :: ·) old, congrArg (a :: ·) new, small, halves⟩

theorem leaves_bound (c : Config) (xs : List Entry) : LeafRun c xs := by
  let ⟨allRows, greedy⟩ := greedy_leaves c [] xs (.inl rfl)
  let ⟨fits, same, sized⟩ := SpliceLeaves.law c xs
  have tail := leaf_tail c _ (fun ys h => (greedy.all ys h).1)
  refine ⟨allRows, greedy, tail, same, sized, ?_⟩
  intro ys mem large many
  have absent : ys ∉ leaves c [] xs := by
    intro h
    cases fits ys h with
    | inl one => exact Nat.ne_of_gt many one
    | inr small => exact Nat.not_le_of_gt large small
  cases tail with
  | inl ok =>
    rw [ok.1] at mem
    exact False.elim (absent mem)
  | inr changed =>
    let ⟨pre, a, b, l, r, old, new, _, _⟩ := changed
    refine ⟨pre, l, r, new, ?_⟩
    rw [new] at mem
    cases List.mem_append.mp mem with
    | inl h =>
      rw [old] at absent
      exact False.elim (absent (List.mem_append.mpr (.inl h)))
    | inr h =>
      cases List.mem_cons.mp h with
      | inl eq => exact .inl eq
      | inr last => exact .inr (List.eq_of_mem_singleton last)

end FillBounds
