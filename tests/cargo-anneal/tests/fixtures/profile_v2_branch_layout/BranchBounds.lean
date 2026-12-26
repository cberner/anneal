-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafBounds
import SpliceBranches

namespace FillBounds
open Spec Splice

private theorem pair_tail (c : Config) (a b : List Arm)
    (greedy : Greedy (BranchRoom c) (BranchStop c) [a, b])
    (sized : ∀ ys, ys ∈ repairTail [a,b] → 2 ≤ ys.length) :
    BranchTail c [a,b] (repairTail [a,b]) := by
  rw [repairTail] at sized ⊢
  by_cases one : b.length = 1
  · rw [ite_eq_left one]
    cases b with
    | nil => cases one
    | cons x xs =>
      have nil := List.eq_nil_of_length_eq_zero (Nat.succ.inj one)
      subst xs
      cases greedy with
      | step fits full _ =>
        have stop := full x [] rfl
        refine .inr ⟨[],a,x,rfl,?_⟩
        cases Nat.lt_or_ge 65535 a.length with
        | inl big =>
          have limit : a.length = 65536 := Nat.le_antisymm fits.2.1 big
          rw [ite_eq_left big]
          refine .inr ⟨limit, ?_, ?_⟩
          · rw [List.dropLast_eq_take, limit]; rfl
          · rw [List.length_append, List.length_drop, limit]; rfl
        | inr room =>
          rw [ite_eq_right (Nat.not_lt_of_ge room)]
          refine .inl ⟨room, rfl, ?_⟩
          rw [next_child]
          exact stop.2.resolve_left (Nat.ne_of_lt (Nat.lt_succ_of_le room))
  · rw [ite_eq_right one] at sized ⊢
    exact .inl ⟨rfl, sized⟩

private theorem branch_tail (c : Config) (raw : List (List Arm))
    (greedy : Greedy (BranchRoom c) (BranchStop c) raw)
    (sized : ∀ ys, ys ∈ repairTail raw → 2 ≤ ys.length) :
    BranchTail c raw (repairTail raw) := by
  induction raw with
  | nil => exact .inl ⟨rfl, sized⟩
  | cons a rest ih =>
    cases rest with
    | nil => exact .inl ⟨rfl, sized⟩
    | cons b tail =>
      cases tail with
      | nil => exact pair_tail c a b greedy sized
      | cons d tail =>
        rw [repairTail] at sized ⊢
        cases greedy with
        | step _ _ later =>
          cases ih later (fun ys h => sized ys (.tail _ h)) with
          | inl same =>
            exact .inl ⟨congrArg (a :: ·) same.1, sized⟩
          | inr changed =>
            let ⟨pre, u, x, old, repair⟩ := changed
            refine .inr ⟨a :: pre, u, x, congrArg (a :: ·) old, ?_⟩
            cases repair with
            | inl merged =>
              exact .inl ⟨merged.1, congrArg (a :: ·) merged.2.1, merged.2.2⟩
            | inr lent =>
              exact .inr ⟨lent.1, congrArg (a :: ·) lent.2.1, lent.2.2⟩

private theorem bytes_mono {xs ys : List Bytes} (sub : xs.Sublist ys) :
    xs.flatten.length ≤ ys.flatten.length := by
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih =>
    rw [List.flatten_cons, List.length_append]
    exact Nat.le_trans ih (Nat.le_add_left _ _)
  | cons_cons _ _ ih =>
    rw [List.flatten_cons, List.flatten_cons, List.length_append, List.length_append]
    exact Nat.add_le_add_left ih _

private theorem smaller (c : Config) (xs : List Arm) :
    used c xs.dropLast ≤ used c xs := by
  have sub : xs.dropLast.Sublist xs := by
    rw [List.dropLast_eq_take]
    exact List.take_sublist _ _
  have keys := SpliceBranches.omitLast sub
  have order := keys.length_le
  have offsets : offsetBytes xs.dropLast.dropLast.length c.keyWidth.isSome ≤
      offsetBytes xs.dropLast.length c.keyWidth.isSome := by
    unfold offsetBytes
    cases c.keyWidth.isSome
    · exact Nat.mul_le_mul_left 4 order
    · exact Nat.le_refl _
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add_left
      (Nat.mul_le_mul_left 24 (Nat.succ_le_succ order)) 8) offsets)
    (bytes_mono (keys.map Arm.key))

theorem branches_bound (c : Config) (xs : List Arm) (enough : 2 ≤ xs.length) :
    BranchRun c xs := by
  let ⟨rows, greedy⟩ := greedy_branches c [] xs (.inl rfl)
  let ⟨same, sized⟩ := SpliceBranches.law c xs enough
  have tail := branch_tail c _ greedy (fun ys h => (sized ys h).1)
  refine ⟨rows, greedy, tail, same, sized, ?_⟩
  intro ys mem large many
  have absent : ys ∉ branches c [] xs := by
    intro h
    exact Nat.not_le_of_gt large ((greedy.all _ h).2.2.resolve_left
      (Nat.not_le_of_gt many))
  cases tail with
  | inl ok =>
    rw [ok.1] at mem
    exact False.elim (absent mem)
  | inr changed =>
    let ⟨pre, a, x, old, casesTail⟩ := changed
    have later : ys ∉ pre := fun h => absent
      (old.symm ▸ List.mem_append.mpr (.inl h))
    cases casesTail with
    | inl merged =>
      let ⟨_, out, _⟩ := merged
      rw [out] at mem
      have last := List.eq_of_mem_singleton ((List.mem_append.mp mem).resolve_left later)
      exact ⟨pre, a, x, old, by rw [out, last], last⟩
    | inr lent =>
      let ⟨full, out, count⟩ := lent
      rw [out] at mem
      cases List.mem_cons.mp ((List.mem_append.mp mem).resolve_left later) with
      | inl eq =>
        subst ys
        have here : a ∈ branches c [] xs := by
          rw [old]
          exact List.mem_append.mpr (.inr (.head _))
        have fits := (greedy.all a here).2.2.resolve_left
          (by rw [full]; decide)
        exact False.elim (Nat.not_le_of_gt large (Nat.le_trans (smaller c a) fits))
      | inr last =>
        cases List.eq_of_mem_singleton last
        exact False.elim (Nat.ne_of_gt many count)

theorem runs : Runs := ⟨cut, pack, leaves_bound, branches_bound⟩

end FillBounds
