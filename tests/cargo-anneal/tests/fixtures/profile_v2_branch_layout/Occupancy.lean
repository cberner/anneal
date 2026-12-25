-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Tree

namespace Occupancy
open Spec

private theorem cons_size (e : Entry) (xs : List Entry) :
    payload (e :: xs) = e.1.length + e.2.length + payload xs := by
  unfold payload
  rw [List.map_cons, List.map_cons, List.flatten_cons, List.flatten_cons,
    List.length_append, List.length_append, Nat.add_assoc, Nat.add_assoc,
    Nat.add_left_comm _ e.2.length]

-- The loop accumulates bytes from whole records. Subtracting each
-- record's size from the target gives the same stopping position.
private theorem cut (xs : List Entry) (ne : xs ≠ []) (target : Nat) :
    (∀ k, 0 < k → k < division target xs → payload (xs.take k) < target) ∧
    (target ≤ payload (xs.take (division target xs)) ∨
      division target xs + 1 = xs.length) := by
  induction xs generalizing target with
  | nil => exact False.elim (ne rfl)
  | cons x xs ih =>
    cases xs with
    | nil =>
      exact ⟨fun k _ hi => False.elim (Nat.not_lt_zero k hi), .inr rfl⟩
    | cons y ys =>
      let n := x.1.length + x.2.length
      rw [division]
      by_cases done : target ≤ n
      · rw [ite_eq_left done]
        refine ⟨fun k pos hi => False.elim (Nat.not_lt_of_ge pos hi), .inl ?_⟩
        rw [List.take_succ_cons, cons_size]
        exact Nat.le_trans done (Nat.le_add_right _ _)
      · rw [ite_eq_right done]
        let ⟨before, final⟩ := ih (List.cons_ne_nil _ _) (target - n)
        constructor
        · intro k pos hk
          cases k with
          | zero => cases pos
          | succ k =>
            rw [List.take_succ_cons, cons_size]
            cases k with
            | zero => exact Nat.lt_of_not_ge done
            | succ k =>
              rw [Nat.add_comm]
              exact Nat.lt_sub_iff_add_lt.mp
                (before _ (Nat.zero_lt_succ _) (Nat.lt_of_succ_lt_succ hk))
        · cases final with
          | inl reached =>
            left
            rw [List.take_succ_cons, cons_size]
            exact Nat.sub_le_iff_le_add'.mp reached
          | inr last => exact .inr (congrArg Nat.succ last)

private theorem saturated {n : Nat} (room : n ≤ 131070) (i : Nat) :
    clamp n i = i ∨ clamp n i = 65535 ∨ n - clamp n i = 65535 := by
  unfold clamp
  cases Nat.le_total (n - 65535) i with
  | inl low =>
    rw [Nat.max_eq_left low]
    cases Nat.le_total i 65535 with
    | inl hi => exact .inl (Nat.min_eq_left hi)
    | inr hi => exact .inr (.inl (Nat.min_eq_right hi))
  | inr low =>
    rw [Nat.max_eq_right low,
      Nat.min_eq_left (show n - 65535 ≤ 65535 from
        Nat.sub_le_iff_le_add.mpr room)]
    cases Nat.le_total 65535 n with
    | inl h => exact .inr (.inr (Nat.sub_sub_self h))
    | inr h =>
      have zero := Nat.sub_eq_zero_of_le h
      rw [zero] at low
      exact .inl (zero.trans (Nat.eq_zero_of_le_zero low).symm)

private theorem unsplit (c : Config) (xs : List Entry)
    (one : pack c xs = [xs]) :
    xs.length = 1 ∨ leafSize c xs ≤ c.pageSize := by
  unfold pack at one
  split at one
  · have impossible : 2 = 1 := congrArg List.length one
    cases impossible
  · rename_i no
    cases xs with
    | nil => cases one
    | cons x xs =>
      cases xs with
      | nil => exact .inl rfl
      | cons y ys => exact .inr (Nat.le_of_not_lt (fun over =>
          no ⟨Nat.succ_lt_succ (Nat.zero_lt_succ ys.length), .inl over⟩))

private theorem merger (c : Config) (kept peer : List Entry) :
    absorbs c kept peer = true ↔
      kept ≠ [] ∧ leafSize c kept < Nat.div c.pageSize 3 ∧
      (peer.length = 1 → leafSize c peer < c.pageSize) := by
  unfold absorbs
  rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · intro h
    let ⟨⟨nonempty, small⟩, except⟩ := h
    refine ⟨nonempty, small, fun single => Nat.lt_of_not_ge (fun big => ?_)⟩
    rw [decide_eq_true single, decide_eq_true big] at except
    cases except
  · intro h
    let ⟨nonempty, small, exception⟩ := h
    refine ⟨⟨nonempty, small⟩, ?_⟩
    by_cases single : peer.length = 1
    · rw [decide_eq_false (Nat.not_le_of_gt (exception single))]
      exact Bool.and_false _
    · rw [decide_eq_false single]; rfl

private theorem branches (c : Config) (n bytes : Nat) (room : n ≤ 131071) :
    (splitBranch c n bytes →
      let i := Nat.div n 2
      0 < i ∧ i ≤ 65535 ∧ 0 < n - (i + 1) ∧ n - (i + 1) ≤ 65535) ∧
    (¬ splitBranch c n bytes → n ≤ 65535 ∧
      (n ≤ 2 ∨ branchSize n bytes c.keyWidth.isSome ≤ c.pageSize)) := by
  constructor
  · intro split i
    let ⟨left, right⟩ := Tree.midpoint split.1
    have fits : i ≤ 65535 := Nat.le_of_lt_succ
      ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (Nat.lt_succ_of_le room))
    refine ⟨left, fits, Nat.sub_pos_of_lt right, Nat.le_trans ?_ fits⟩
    apply Nat.sub_le_iff_le_add.mpr
    have under := Nat.lt_div_mul_add (a := n) (by decide : 0 < 2)
    rw [Nat.mul_two] at under
    rw [← Nat.add_assoc]
    exact Nat.le_of_lt_succ under
  · intro no
    refine ⟨Nat.le_of_not_lt (fun h =>
      no ⟨Nat.le_trans (by decide : 3 ≤ 65536) h, .inr h⟩), ?_⟩
    cases Nat.lt_or_ge n 3 with
    | inl h => exact .inl (Nat.le_of_lt_succ h)
    | inr h => exact .inr (Nat.le_of_not_lt (fun over => no ⟨h, .inl over⟩))

theorem law : OccupancyLaw := by
  refine ⟨?_, unsplit, merger, branches⟩
  intro xs count room half i j
  have nonempty := List.length_pos_iff.mp (Nat.lt_trans (by decide) count)
  let ⟨before, stop⟩ := cut xs nonempty half
  let ⟨lo, hi⟩ := Tree.split_bounds xs count half
  let ⟨first, last, l, r⟩ := Tree.clamped room lo hi
  exact ⟨before, stop, first, last, l, r, saturated room i⟩

end Occupancy
