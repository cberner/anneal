-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PhysicalSpec
import PaymentHistory
import Init.Data.List.Nat.TakeDrop

namespace Update.Descent.Physical
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine

open Machine.Payment Blocks

variable {σ τ : Type}

variable {db : Direct.Backend τ} {c : Config} {h : History τ}
   {q : Schedule} {i j n : Nat} {rs more : List Request}

-- Keep the propext-only foundation of the rest of the receipt.
-- The library's take_add also uses choice and quotients.
theorem joinTake {α : Type} {l : List α} {i j : Nat} :
    l.take (i + j) = l.take i ++ (l.drop i).take j := by
  have eq := List.take_append_drop i (l.take (i + j))
  rw [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _),
    ← List.take_drop] at eq
  exact eq.symm

theorem counted {writes : List (Page × Option Bytes)} {read : Nat → Store}
    (ok : check c read i rs writes = true) : rs.length = writes.length := by
  induction rs generalizing i writes with
  | nil => cases writes with
    | nil => rfl
    | cons => cases ok
  | cons r rs ih =>
    cases writes with
    | nil => cases ok
    | cons w ws =>
      obtain ⟨p, out⟩ := w
      simp only [check, Bool.and_eq_true] at ok
      exact congrArg Nat.succ (ih ok.2)

theorem Matches.size (ok : Matches db c h i j rs) : j = i + rs.length := by
  have bound : j - i ≤ (h.writes.drop i).length := by
    rw [List.length_drop]
    exact Nat.sub_le_sub_right ok.2.1 _
  rw [counted ok.2.2, List.length_take_of_le bound, Nat.add_sub_of_le ok.1]

private theorem extend {xs ys : List (Page × Option Bytes)} {read : Nat → Store}
    (first : check c read i rs xs = true)
    (rest : check c read (i + rs.length) more ys = true) :
    check c read i (rs ++ more) (xs ++ ys) = true := by
  induction rs generalizing xs i with
  | nil =>
    cases xs with
    | nil => exact rest
    | cons => cases first
  | cons r rs ih =>
    cases xs with
    | nil => cases first
    | cons w ws =>
      obtain ⟨p, out⟩ := w
      simp only [List.cons_append, check, Bool.and_eq_true] at first ⊢
      refine ⟨first.1, ih first.2 ?_⟩
      rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm] at rest
      exact rest

-- Adjacent checks use the same private state at the join. Neither
-- the state nor the byte cursor starts over at an inner return.
theorem Matches.join (left : Matches db c h 0 i rs)
    (right : Matches db c h i j more) :
    Matches db c h 0 j (rs ++ more) := by
  have first := left.2.2
  simp only [List.drop_zero, Nat.sub_zero] at first
  refine ⟨Nat.zero_le _, right.2.1, ?_⟩
  simp only [List.drop_zero, Nat.sub_zero]
  have parts := joinTake (l := h.writes) (i := i) (j := j - i)
  rw [Nat.add_sub_of_le right.1] at parts
  rw [parts]
  refine extend first ?_
  rw [← left.size]
  exact right.2.2

-- Select the charge of a single return without touching any charges
-- in the remaining root phase.
theorem Matches.slice {tail}
    (left : Matches db c h 0 i rs) (right : Matches db c h i j more)
    (all : q.requests = rs ++ more ++ tail) : batch q i j = more := by
  rw [batch, pending, all, List.append_assoc, right.size, Nat.add_sub_cancel_left]
  have n := left.size
  rw [Nat.zero_add] at n
  rw [n, List.drop_left, List.take_left]

end Update.Descent.Physical
