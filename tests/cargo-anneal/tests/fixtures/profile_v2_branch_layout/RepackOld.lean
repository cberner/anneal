-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RepackSpec
import Neighbors
import LevelLive

namespace TreeFlow.Repack
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget Grow Repair
open Splice (Arm)
open Level

variable {p : Parent} {c : Config} {xs : List Arm} {x : Arm} {i n : Nat}

theorem preservedCall (p : Parent) (i : Nat) : Preserved p i := by
  unfold Preserved original elem saveKey asks
  cases key p i with
  | none =>
    exact .call rfl (.jump rfl (.call rfl (.jump rfl (.call rfl
      (.jump rfl (.jump rfl (.done rfl rfl)))))))
  | some k =>
    exact .call rfl (.jump rfl (.call rfl (.jump rfl (.call rfl
      (.jump rfl (.call rfl (.jump rfl (.done rfl rfl))))))))

theorem originalKey (valid : p.Valid) (eq : key p i = some k) : Key p.c k :=
  valid.2.2.2.2.2.2 _ (List.mem_of_getElem? eq)

theorem defined (valid : p.Valid) (has : i + 1 < p.n) :
    key p i = some (original p i).key := by
  have next := valid.2.2.2.1
  rw [next] at has
  unfold original Arm.key key
  rw [List.getElem?_eq_getElem (Nat.lt_of_succ_lt_succ has)]
  rfl

theorem keepCount (p : Parent) (i n : Nat) :
    (keepNodes p i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [keepNodes, List.length_cons, ih]

theorem safe (valid : p.Valid) (endAt : i + n ≤ p.n) :
    Sound p.c (keepNodes p i n) := by
  induction n generalizing i with
  | zero => exact fun _ h => nomatch h
  | succ n ih =>
    have more : i + 1 + n ≤ p.n := by rw [Nat.add_right_comm]; exact endAt
    intro x mem
    rw [keepNodes] at mem
    cases mem with
    | head =>
      have pos : i < p.n := Nat.le_trans (Nat.le_add_right _ _) more
      exact ⟨((reads valid).1 i pos).2, fun _ h => originalKey valid h⟩
    | tail _ m => exact ih more _ m

theorem allKeys (valid : p.Valid) (endAt : i + n < p.n) :
    Complete (keepNodes p i n) := by
  induction n generalizing i with
  | zero => exact fun _ h => nomatch h
  | succ n ih =>
    have more : i + 1 + n < p.n := by rw [Nat.add_right_comm]; exact endAt
    intro x mem
    rw [keepNodes] at mem
    cases mem with
    | head => exact defined valid (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) more)
    | tail _ m => exact ih more _ m

theorem most (valid : p.Valid) (endAt : i + n ≤ p.n) :
    Known (keepNodes p i n) := by
  induction n generalizing i with
  | zero => exact fun _ h => nomatch h
  | succ n ih =>
    have more : i + 1 + n ≤ p.n := by rw [Nat.add_right_comm]; exact endAt
    cases n with
    | zero => exact fun _ h => nomatch h
    | succ n =>
      have pos : i + 1 < p.n :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right _ _)) more
      apply appendKnown (xs := [original p i]) _ (ih more)
      intro x m
      cases List.eq_of_mem_singleton m
      exact defined valid pos

end TreeFlow.Repack
