-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SpliceSpec
import Init.Data.List.Nat.TakeDrop
import Init.Data.List.Sublist

namespace SpliceBranches
open Splice

theorem omitLast {α} {xs ys : List α} (h : xs.Sublist ys) :
    xs.dropLast.Sublist ys.dropLast := by
  induction h with
  | slnil => exact .slnil
  | @cons l r a sub ih =>
    cases r with
    | nil => exact ih
    | cons => exact .cons a ih
  | @cons_cons l r a sub ih =>
    cases l with
    | nil => exact List.nil_sublist _
    | cons x xs =>
      cases r with
      | nil => exact False.elim (Nat.not_lt_of_ge sub.length_le (Nat.succ_pos _))
      | cons => exact .cons_cons a ih

-- A branch stores one fewer key than it has children. Only a neighbor
-- with exactly 65536 children must lend its last child to the singleton.
private theorem repair_singleton (a : List Arm) (x : Arm)
    (lo : 2 ≤ a.length) (hi : a.length ≤ 65536) :
    (repairTail [a, [x]]).flatten = a ++ [x] ∧
    ∀ ys, ys ∈ repairTail [a, [x]] → 2 ≤ ys.length ∧ ys.length ≤ 65536 := by
  rw [repairTail, ite_eq_left List.length_singleton]
  cases Nat.lt_or_ge 65535 a.length with
  | inl full =>
    have count : a.length = 65536 := Nat.le_antisymm hi full
    rw [ite_eq_left full]
    refine ⟨?_, ?_⟩
    · rw [List.flatten_cons, List.flatten_cons, List.flatten_nil,
        List.append_nil, ← List.append_assoc, List.take_append_drop]
    intro ys mem
    cases List.mem_cons.mp mem with
    | inl first =>
      subst ys
      rw [List.length_take_of_le (Nat.sub_le _ _), count]
      decide
    | inr last =>
      cases List.eq_of_mem_singleton last
      rw [List.length_append, List.length_drop, List.length_singleton, count]
      decide
  | inr fits =>
    rw [ite_eq_right (Nat.not_lt_of_ge fits)]
    refine ⟨List.append_nil _, ?_⟩
    intro ys mem
    cases List.eq_of_mem_singleton mem
    rw [List.length_append]
    exact ⟨Nat.le.step lo, Nat.succ_le_succ fits⟩

-- Repair only looks at the final two chunks. If the suffix consists of
-- one chunk, its lower bound rules out a repair across this cut.
private theorem repair_cons (a : List Arm) (rest : List (List Arm))
    (large : ∀ ys, ys ∈ repairTail rest → 2 ≤ ys.length) :
    repairTail (a :: rest) = a :: repairTail rest := by
  cases rest with
  | nil => rfl
  | cons b bs =>
    cases bs with
    | nil =>
      have enough : 1 < b.length := large b (.head _)
      rw [repairTail, ite_eq_right (Nat.ne_of_gt enough)]
      rfl
    | cons d ds => rfl

-- At each cut the pending chunk is complete. The remaining children
-- form an independent splice unless the cut strands just one child.
private theorem pack_pending (c : Spec.Config) (pending xs : List Arm)
    (limit : pending.length ≤ 65536) (enough : 2 ≤ (pending ++ xs).length) :
    let plan := repairTail (branches c pending xs)
    plan.flatten = pending ++ xs ∧
      ∀ ys, ys ∈ plan → 2 ≤ ys.length ∧ ys.length ≤ 65536 := by
  induction xs generalizing pending with
  | nil =>
    rw [List.append_nil] at enough
    cases pending with
    | nil => cases enough
    | cons p ps =>
      refine ⟨rfl, ?_⟩
      intro ys mem
      cases List.eq_of_mem_singleton mem
      exact ⟨enough, limit⟩
  | cons x xs ih =>
    rw [branches]
    split
    · rename_i cut
      cases xs with
      | nil => exact repair_singleton pending x cut.1 limit
      | cons y ys =>
        let ⟨same, sizes⟩ := ih [x] (by decide : 1 ≤ 65536)
          (Nat.le_add_left 2 ys.length)
        rw [repair_cons pending _ (fun zs hz => (sizes zs hz).1)]
        refine ⟨congrArg (pending ++ ·) same, ?_⟩
        intro zs mem
        cases List.mem_cons.mp mem with
        | inl first => subst zs; exact ⟨cut.1, limit⟩
        | inr later => exact sizes zs later
    · rename_i noCut
      have room : pending.length ≤ 65535 := Nat.le_of_not_lt (fun full =>
        noCut ⟨Nat.le_trans (by decide : 2 ≤ 65536) full, .inr full⟩)
      have same : (pending ++ [x]) ++ xs = pending ++ (x :: xs) :=
        List.append_assoc pending [x] xs
      rw [← same] at enough ⊢
      refine ih _ ?_ enough
      rw [List.length_append]
      exact Nat.succ_le_succ room

/-- The repaired plan preserves every child in order. Each branch has
between one and 65535 separator keys. -/
theorem law : Splice.BranchLaw := by
  intro c xs enough
  exact pack_pending c [] xs (Nat.zero_le _) enough

end SpliceBranches
