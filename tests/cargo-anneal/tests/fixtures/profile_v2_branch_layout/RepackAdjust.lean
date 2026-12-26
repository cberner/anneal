-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RepackOld

namespace TreeFlow.Repack
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget Grow Repair
open Splice (Arm)
open Level

variable {p : Parent} {c : Config} {xs ys : List Arm} {x : Arm} {i n : Nat}
  {rest : List Event}

theorem adjusted (p : Parent) (xs : List Arm) :
    (adjust p xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons => rw [adjust, List.length_cons, ih]; rfl

theorem sound (valid : p.Valid) (h : Sound p.c xs) :
    Sound p.c (adjust p xs) := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    cases xs with
    | nil =>
      have entry := h x (.head _)
      intro a m
      cases List.eq_of_mem_singleton m
      unfold completeLast
      cases x.k with
      | none => exact ⟨entry.1, fun _ found => originalKey valid found⟩
      | some => exact entry
    | cons y ys =>
      intro a m
      rw [adjust] at m
      cases m with
      | head => exact h x (.head _)
      | tail _ m => exact ih (fun _ mem => h _ (.tail x mem)) _ m

theorem known (p : Parent) (h : Known xs) : Known (adjust p xs) := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    cases xs with
    | nil => exact fun _ m => nomatch m
    | cons y ys =>
      have ht : Known (y :: ys) := fun _ m => h _ (.tail x m)
      apply appendKnown (xs := [x]) _ (ih ht)
      intro a m
      cases List.eq_of_mem_singleton m
      exact h x (.head _)

theorem allKnown (valid : p.Valid) (h : Known xs) (after : p.i + 1 < p.n) :
    Complete (adjust p xs) := by
  induction xs with
  | nil => exact fun _ m => nomatch m
  | cons x xs ih =>
    cases xs with
    | nil =>
      intro a m
      cases List.eq_of_mem_singleton m
      unfold completeLast
      cases e : x.k with
      | none => exact defined valid after
      | some k => unfold Arm.key; rw [e]; rfl
    | cons y ys =>
      have ht : Known (y :: ys) := fun _ m => h _ (.tail x m)
      apply appendComplete (xs := [x]) _ (ih ht)
      intro a m
      cases List.eq_of_mem_singleton m
      exact h x (.head _)

theorem count (valid : p.Valid) (xs : List Arm) :
    (children p xs).length = room p xs := by
  have pos := valid.2.1
  unfold children before after room slots
  rw [List.length_append, List.length_append, keepCount, adjusted, keepCount,
    Nat.add_right_comm, Nat.add_comm p.i (p.n - (p.i + 1))]
  have eq : p.n - (p.i + 1) + p.i = p.n - 1 := by
    rw [Nat.add_comm p.i, ← Nat.sub_sub, Nat.sub_add_cancel
      (Nat.le_sub_of_add_le pos)]
  rw [eq]

theorem smallCount (valid : p.Valid) : p.n ≤ 65536 := by
  rw [valid.2.2.2.1]
  exact Nat.succ_le_succ valid.2.2.2.2.1

theorem extra (valid : p.Valid) (h : Compact p.c xs) :
    2 ≤ room p xs ∧ room p xs < 2 ^ 63 := by
  have many : 1 ≤ p.n - 1 := Nat.sub_le_sub_right valid.2.2.1 1
  have rest : p.n - 1 ≤ 65535 := Nat.sub_le_sub_right (smallCount valid) 1
  exact ⟨Nat.add_le_add many (List.length_pos_iff.mpr h.1.one),
    Nat.lt_of_le_of_lt (Nat.add_le_add rest (Nat.le_of_lt h.2)) (by decide)⟩

end TreeFlow.Repack
