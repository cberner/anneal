-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FlowVectorSpec
import Init.Data.List.Nat.TakeDrop

namespace TreeFlow
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

theorem scanHead {α : Type} {xs ys : List α} {x : α} {i : Nat}
    (h : xs.drop i = x :: ys) (f : α → Data) :
    i < (xs.map f).length ∧ (xs.map f)[i]? = some (f x) ∧ xs.drop (i + 1) = ys := by
  have found : xs[i]? = some x := by
    rw [← List.head?_drop, h]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_map]
    exact (List.getElem?_eq_some_iff.mp found).1
  · rw [List.getElem?_map, found]
    rfl
  · rw [← List.tail_drop, h]
    rfl

theorem scanEnd {α : Type} {xs : List α} {i : Nat}
    (h : xs.drop i = []) (f : α → Data) : (xs.map f).length ≤ i := by
  rw [List.length_map]
  exact List.drop_eq_nil_iff.mp h

end TreeFlow
