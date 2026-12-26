-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FillBoundsSpec
import Init.Data.List.Nat.TakeDrop

namespace FillBounds
open Spec Splice

theorem Greedy.all {α : Type} {fits : List α → Prop} {stop : List α → α → Prop}
    {groups : List (List α)} (g : Greedy fits stop groups) :
    ∀ ys, ys ∈ groups → fits ys := by
  induction g with
  | done => intro _ h; cases h
  | step good _ _ ih =>
    intro ys mem
    cases mem with
    | head => exact good
    | tail _ h => exact ih _ h

theorem greedy_leaves (c : Config) (pending xs : List Entry)
    (room : pending = [] ∨ Ordinary c pending) :
    (leaves c pending xs).flatten = pending ++ xs ∧
    Greedy (Ordinary c) (LeafStop c) (leaves c pending xs) := by
  induction pending, xs using leaves.induct c with
  | case1 pending =>
    cases pending with
    | nil => exact ⟨rfl, .done⟩
    | cons p ps =>
      exact ⟨rfl, .step (room.resolve_left (List.cons_ne_nil _ _))
        (fun _ _ bad => by cases bad) .done⟩
  | case2 pending x xs more close ih =>
    rw [leaves, ite_eq_left close]
    have ne : pending ≠ [] := by
      intro eq
      subst pending
      exact Nat.lt_irrefl 1 close.1
    have fits := room.resolve_left ne
    let ⟨rows, tail⟩ := ih (.inr ⟨⟨List.cons_ne_nil _ _, (by decide : 1 ≤ 65535)⟩, .inl rfl⟩)
    refine ⟨congrArg (pending ++ ·) rows, .step fits ?_ tail⟩
    intro y ys h
    rw [rows] at h
    cases h
    cases close.2 with
    | inl over => exact .inr over
    | inr count =>
      rw [List.length_append, List.length_singleton] at count
      exact .inl (Nat.le_antisymm fits.1.2 (Nat.le_of_lt_succ count))
  | case3 pending x xs more openPage ih =>
    rw [leaves, ite_eq_right openPage]
    have ne : more ≠ [] := by
      apply List.length_pos_iff.mp
      rw [List.length_append, List.length_singleton]
      exact Nat.succ_pos _
    have size : more.length ≤ 65535 := Nat.le_of_not_lt fun over =>
      openPage ⟨Nat.lt_trans (by decide : 1 < 65535) over, .inr over⟩
    have fits : Ordinary c more := by
      refine ⟨⟨ne, size⟩, ?_⟩
      cases Nat.eq_or_lt_of_le (List.length_pos_iff.mpr ne) with
      | inl one => exact .inl one.symm
      | inr many =>
        exact .inr (Nat.le_of_not_lt fun over => openPage ⟨many, .inl over⟩)
    let ⟨rows, tail⟩ := ih (.inr fits)
    exact ⟨rows.trans (List.append_assoc pending [x] xs), tail⟩

theorem next_child (c : Config) (xs : List Arm) (x : Arm) :
    used c (xs ++ [x]) = charge c xs := by
  rw [used, List.dropLast_append_cons, List.dropLast_singleton, List.append_nil]

theorem greedy_branches (c : Config) (pending xs : List Arm)
    (room : pending = [] ∨ BranchRoom c pending) :
    (branches c pending xs).flatten = pending ++ xs ∧
    Greedy (BranchRoom c) (BranchStop c) (branches c pending xs) := by
  induction xs generalizing pending with
  | nil =>
    cases pending with
    | nil => exact ⟨rfl, .done⟩
    | cons p ps =>
      exact ⟨rfl, .step (room.resolve_left (List.cons_ne_nil _ _))
        (fun _ _ bad => by cases bad) .done⟩
  | cons x xs ih =>
    rw [branches]
    split
    · rename_i close
      have ne := List.length_pos_iff.mp
        (Nat.lt_of_lt_of_le (by decide : 0 < 2) close.1)
      have fits := room.resolve_left ne
      let ⟨rows, tail⟩ := ih [x] (.inr
        ⟨List.cons_ne_nil _ _, (by decide : 1 ≤ 65536), .inl (by decide : 1 ≤ 2)⟩)
      refine ⟨congrArg (pending ++ ·) rows, .step fits ?_ tail⟩
      intro y ys _
      refine ⟨close.1, ?_⟩
      cases close.2 with
      | inl over => exact .inr over
      | inr count => exact .inl (Nat.le_antisymm fits.2.1 count)
    · rename_i openPage
      have small : pending.length ≤ 65535 := Nat.le_of_not_lt fun over =>
        openPage ⟨Nat.le_trans (by decide : 2 ≤ 65536) over, .inr over⟩
      have fits : BranchRoom c (pending ++ [x]) := by
        refine ⟨?_, ?_, ?_⟩
        · rw [← List.length_pos_iff, List.length_append, List.length_singleton]
          exact Nat.succ_pos _
        · rw [List.length_append, List.length_singleton]
          exact Nat.succ_le_succ small
        rw [List.length_append, List.length_singleton, next_child]
        cases Nat.lt_or_ge pending.length 2 with
        | inl few => exact .inl few
        | inr many =>
          exact .inr (Nat.le_of_not_lt fun over => openPage ⟨many, .inl over⟩)
      let ⟨rows, tail⟩ := ih _ (.inr fits)
      exact ⟨rows.trans (List.append_assoc pending [x] xs), tail⟩

end FillBounds
