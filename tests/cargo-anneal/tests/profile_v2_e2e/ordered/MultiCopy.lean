-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiBuildSpec
import Init.Data.List.Lemmas

namespace TableProgress.Multi.Map
open Spec Dispatch Point TableApi

-- Once the insertion or deletion point has passed, every old value is
-- copied exactly once and the end check cannot append a second copy.
private theorem after (add m pos v) (xs : List Bytes) (i : Nat)
    (past : pos < i) (endPos : pos < m ∨ add = false) :
    appended (rebuild add m pos v i xs) = xs := by
  induction xs generalizing i with
  | nil =>
    cases add with
    | false => rfl
    | true =>
      have ne : pos ≠ m := Nat.ne_of_lt (endPos.resolve_right (by decide))
      simp only [rebuild, ite_true, ite_eq_right ne]
      rfl
  | cons x xs ih =>
    rw [rebuild, ite_eq_right (Nat.ne_of_gt past)]
    exact congrArg (List.cons x) (ih (i+1) (Nat.lt_succ_of_lt past))

private theorem before (m v) (l r : List Bytes) (i : Nat)
    (endPos : i + l.length + r.length = m) :
    appended (rebuild true m (i+l.length) v i (l ++ r)) = l ++ v :: r ∧
    appended (rebuild false (m+1) (i+l.length) v i (l ++ v :: r)) = l ++ r := by
  induction l generalizing i with
  | nil =>
    change i + r.length = m at endPos
    change appended (rebuild true m i v i r) = v :: r ∧
      appended (rebuild false (m+1) i v i (v :: r)) = r
    constructor
    · cases r with
      | nil =>
        change i = m at endPos
        simp only [rebuild, ite_true, ite_eq_left endPos]
        rfl
      | cons x xs =>
        have lt : i < m := by
          rw [← endPos]
          exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
        rw [rebuild, ite_eq_left rfl]
        exact congrArg (List.cons v) (congrArg (List.cons x)
          (after true m i v xs (i+1) (Nat.lt_succ_self _) (.inl lt)))
    · rw [rebuild, ite_eq_left rfl]
      exact after false _ i v r (i+1) (Nat.lt_succ_self _) (.inr rfl)
  | cons x l ih =>
    have move : i + (x :: l).length = i + 1 + l.length := by
      rw [List.length_cons, Nat.add_succ, Nat.succ_add]
    rw [move] at endPos
    have ne : i ≠ i+1+l.length :=
      Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _))
    have rest := ih (i+1) endPos
    rw [move, List.cons_append, List.cons_append, rebuild, ite_eq_right ne, rebuild,
      ite_eq_right ne]
    exact ⟨congrArg (List.cons x) rest.1, congrArg (List.cons x) rest.2⟩

theorem rebuilds : Rebuilds := by
  intro l r v
  have h := before (l.length+r.length) v l r 0 (by rw [Nat.zero_add])
  rw [Nat.zero_add] at h
  dsimp only
  rw [List.length_append, List.length_append, List.length_cons, Nat.add_succ]
  exact h

end TableProgress.Multi.Map
