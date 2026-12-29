-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Spec
import Init.Data.List.Lemmas
import Init.Data.List.Pairwise
import Init.Data.List.TakeDrop

namespace Scan

-- The layout fixture checks a propext-only receipt. These one-way
-- list facts avoid function extensionality in the general equivalences.
variable {α : Type} {l r a b : List α}

theorem sameList (length : l.length = r.length)
    (keys : ∀ i, ∀ hi : i < l.length, ∀ hj : i < r.length, l[i] = r[i]) :
    l = r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons => cases length
  | cons x l ih =>
    cases r with
    | nil => cases length
    | cons y r =>
      have head : x = y := keys 0 (Nat.succ_pos _) (Nat.succ_pos _)
      have tail := ih (Nat.succ.inj length)
        (fun i hi hj => keys (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj))
      rw [head, tail]

theorem getIndex {x : α} (mem : x ∈ l) : ∃ i : Nat, l[i]? = some x := by
  let ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp mem
  exact ⟨i, by rw [List.getElem?_eq_getElem hi, eq]⟩

-- Compare two cuts without computing their lengths. The intervening
-- list may be empty, including between different representations of a gap.
theorem between (eq : l ++ r = a ++ b) :
    (∃ xs, a = l ++ xs ∧ r = xs ++ b) ∨ (∃ xs, l = a ++ xs ∧ b = xs ++ r) := by
  induction l generalizing a with
  | nil => exact .inl ⟨a, rfl, eq⟩
  | cons x l ih =>
    cases a with
    | nil => exact .inr ⟨_, rfl, eq.symm⟩
    | cons y a =>
      let ⟨head, tail⟩ := List.cons.inj eq
      subst y
      cases ih tail with
      | inl left =>
        let ⟨xs, one, two⟩ := left
        exact .inl ⟨xs, congrArg (List.cons x) one, two⟩
      | inr right =>
        let ⟨xs, one, two⟩ := right
        exact .inr ⟨xs, congrArg (List.cons x) one, two⟩

theorem dropPrefix {p : α → Bool} (yes : ∀ x, x ∈ l → p x = true) :
    (l ++ r).dropWhile p = r.dropWhile p := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.cons_append, List.dropWhile_cons_of_pos (yes x (.head _))]
    exact ih (fun y hy => yes y (.tail x hy))

theorem takePrefix {p : α → Bool} (yes : ∀ x, x ∈ l → p x = true) :
    (l ++ r).takeWhile p = l ++ r.takeWhile p := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.cons_append, List.takeWhile_cons_of_pos (yes x (.head _)),
      ih (fun y hy => yes y (.tail x hy)), List.cons_append]

theorem afterAppend {p : α → α → Prop} (pair : (l ++ r).Pairwise p) :
    r.Pairwise p := by
  induction l with
  | nil => exact pair
  | cons _ _ ih => exact ih (List.pairwise_cons.mp pair).2

theorem acrossAppend {p : α → α → Prop} (pair : (l ++ r).Pairwise p) :
    ∀ x, x ∈ l → ∀ y, y ∈ r → p x y := by
  induction l with
  | nil => intro _ h; cases h
  | cons a l ih =>
    let ⟨first, tail⟩ := List.pairwise_cons.mp pair
    intro x hx y hy
    cases List.mem_cons.mp hx with
    | inl eq => rw [eq]; exact first y (List.mem_append_right l hy)
    | inr mem => exact ih tail x mem y hy

end Scan
