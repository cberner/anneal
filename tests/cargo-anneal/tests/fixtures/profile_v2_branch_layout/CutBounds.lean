-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FillBoundsSpec
import Occupancy
import Init.Data.List.Nat.TakeDrop

namespace FillBounds
open Spec

theorem payload_append (xs ys : List Entry) :
    payload (xs ++ ys) = payload xs + payload ys := by
  unfold payload
  rw [List.map_append, List.map_append, List.flatten_append, List.flatten_append,
    List.length_append, List.length_append, Nat.add_add_add_comm]

private theorem payload_mono {i j : Nat} (xs : List Entry) (h : i ≤ j) :
    payload (xs.take i) ≤ payload (xs.take j) := by
  have first : (xs.take j).take i = xs.take i := by
    rw [List.take_take, Nat.min_eq_left h]
  have parts := payload_append ((xs.take j).take i) ((xs.take j).drop i)
  rw [List.take_append_drop, first] at parts
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq parts.symm)

theorem offsets_add (a b : Nat) (fixed : Bool) :
    offsetBytes a fixed + offsetBytes b fixed = offsetBytes (a + b) fixed := by
  cases fixed
  · exact (Nat.mul_add 4 a b).symm
  · rfl

theorem leaf_join (c : Config) (l r : List Entry) :
    leafSize c l + leafSize c r = leafSize c (l ++ r) + 4 := by
  unfold leafSize keyStart
  rw [payload_append, List.length_append, Nat.add_add_add_comm,
    Nat.add_add_add_comm _ (offsetBytes _ c.valueWidth.isSome),
    Nat.add_add_add_comm 4 _ 4, offsets_add, offsets_add]
  rw [Nat.add_assoc 4, Nat.add_assoc 4, Nat.add_assoc 4, Nat.add_comm 4]

-- If clamping decreased the cut, the left page is full. If it
-- increased the cut, the right page is full.
private theorem lower {n i : Nat} (h : clamp n i < 65535) :
    i ≤ clamp n i := by
  have hi : i ≤ 65535 := Nat.le_of_not_lt fun over =>
    Nat.not_le_of_gt h (Nat.le_min.mpr
      ⟨Nat.le_trans (Nat.le_of_lt over) (Nat.le_max_left _ _), Nat.le_refl _⟩)
  exact Nat.le_min.mpr ⟨Nat.le_max_left _ _, hi⟩

private theorem upper {n i : Nat} (pos : 0 < i) (h : n - clamp n i < 65535) :
    clamp n i ≤ i := by
  cases Nat.le_total (n - 65535) i with
  | inl le =>
    unfold clamp
    rw [Nat.max_eq_left le]
    exact Nat.min_le_left _ _
  | inr le =>
    have enough := Nat.le_of_lt (Nat.lt_of_sub_pos (Nat.lt_of_lt_of_le pos le))
    have cap : clamp n i ≤ n - 65535 := by
      unfold clamp
      rw [Nat.max_eq_right le]
      exact Nat.min_le_left _ _
    have low := Nat.sub_le_sub_left cap n
    rw [Nat.sub_sub_self enough] at low
    exact False.elim (Nat.not_le_of_gt h low)

theorem cut (c : Config) (xs : List Entry) (many : 1 < xs.length)
    (room : xs.length ≤ 131070) :
    Cut c xs (xs.take (splitAt xs)) (xs.drop (splitAt xs)) := by
  let half := Nat.div (payload xs) 2
  let i := division half xs
  let j := splitAt xs
  let ⟨early, last, start, stop, lhs, rhs, _⟩ := Occupancy.law.1 xs many room
  have length : (xs.take j).length = j :=
    List.length_take_of_le (Nat.le_of_lt stop)
  have count : (xs.drop j).length = xs.length - j := List.length_drop
  have joined := leaf_join c (xs.take j) (xs.drop j)
  rw [List.take_append_drop] at joined
  refine ⟨List.take_append_drop _ _, ?_, ?_, joined, ?_, ?_, ?_⟩
  · rw [LeafCount, ← List.length_pos_iff, length]
    exact ⟨start, lhs⟩
  · rw [LeafCount, ← List.length_pos_iff, count]
    exact ⟨Nat.sub_pos_of_lt stop, rhs⟩
  · cases Nat.eq_or_lt_of_le lhs with
    | inl eq => exact .inr (.inr (length.trans eq))
    | inr lt =>
      have le : i ≤ j := lower lt
      cases last with
      | inl hit => exact .inl (Nat.le_trans hit (payload_mono xs le))
      | inr endAt =>
        have one : xs.length - j ≤ 1 := Nat.sub_le_iff_le_add'.mpr
          (Nat.le_trans (Nat.le_of_eq endAt.symm) (Nat.succ_le_succ le))
        exact .inr (.inl (count.trans (Nat.le_antisymm one (Nat.sub_pos_of_lt stop))))
  · intro before x ends
    by_cases empty : before = []
    · exact .inl empty
    cases Nat.eq_or_lt_of_le rhs with
    | inl eq => exact .inr (.inr (count.trans eq))
    | inr lt =>
      have le : j ≤ i := upper (Tree.split_bounds xs many half).1 lt
      have shorter : before.length < j := by
        rw [← length, ends, List.length_append, List.length_singleton]
        exact Nat.lt_succ_self _
      have prefixEq : xs.take before.length = before := by
        have h := congrArg (List.take before.length) ends
        rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt shorter),
          List.take_left] at h
        exact h
      have low := early _ (List.length_pos_iff.mpr empty) (Nat.lt_of_lt_of_le shorter le)
      rw [prefixEq] at low
      exact .inr (.inl low)
  · intro hit
    apply Nat.le_sub_of_add_le
    have bytes := payload_append (xs.take j) (xs.drop j)
    rw [List.take_append_drop] at bytes
    rw [Nat.add_comm]
    exact Nat.le_trans (Nat.add_le_add_right hit _) (Nat.le_of_eq bytes.symm)

theorem pack (c : Config) (xs : List Entry) (room : xs.length ≤ 131070) :
    PairPlan c xs (Spec.pack c xs) := by
  rw [Spec.pack]
  split
  · rename_i need
    exact .inr (.inr ⟨_, _, rfl, cut c xs need.1 room, need.2⟩)
  · rename_i keep
    cases xs with
    | nil => exact .inl ⟨rfl,rfl⟩
    | cons x xs =>
      have fits : (x :: xs).length ≤ 65535 := Nat.le_of_not_lt fun over =>
        keep ⟨Nat.lt_trans (by decide : 1 < 65535) over, .inr over⟩
      have one : Spec.pack c (x :: xs) = [x :: xs] := by
        rw [Spec.pack, ite_eq_right keep]
        rfl
      exact .inr (.inl ⟨⟨⟨List.cons_ne_nil _ _, fits⟩,
        Occupancy.law.2.1 _ _ one⟩, rfl⟩)

end FillBounds
