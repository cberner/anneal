-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GreedySpec
import Init.Data.List.Lemmas

namespace TreeFlow.Packing
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget

variable {c : Config} {all xs : List Entry} {x : Entry} {i : Nat}
  {done : List Data}

theorem feed (j : Nat) (endAt : i + xs.length = j) :
    Run body_121 leafBuilder 4 (Dispatch.pack
      [(3, buffer all), (7, leafBuilder), (17, .range i j)]) (pushes all xs i) := by
  induction xs generalizing i with
  | nil =>
    have stop : j ≤ i := Nat.le_of_eq endAt.symm
    exact .stop rfl stop (.jump rfl (.done rfl rfl))
  | cons x xs ih =>
    have next : i + 1 + xs.length = j := by rw [Nat.add_right_comm]; exact endAt
    have lo : i < j := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq next)
    refine .more rfl lo (.jump rfl (.call rfl (.call rfl (.jump rfl
      (.trim [3, 7, 17] ?_)))))
    exact ih next

theorem fill (c : Config) (all xs : List Entry) (i : Nat) :
    Fill c all xs i := by
  unfold Fill
  generalize eq : i + xs.length = j
  have len : j - i = xs.length := by rw [← eq, Nat.add_sub_cancel_left]
  rw [← len]
  refine .jump rfl (.call rfl (.jump rfl (.jump rfl (.trim [3, 7, 17] ?_))))
  exact feed j eq

theorem slice (before chunk rest : List Entry) (i : Nat) (x : Entry)
    (h : chunk[i]? = some x) :
    (before ++ chunk ++ rest)[before.length + i]? = some x := by
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h]

end TreeFlow.Packing
