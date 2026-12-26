-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BatchInsertSpec
import LeafSafety

namespace TreeFlow.Rebuild
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget LeafCall

variable {a : Source} {d : Directory} {s : Store} {x : Slot} {kv : Entry}
  {l r : List Entry}

theorem old (x : Slot) (kv : Entry) (l r : List Entry) :
    (l ++ r).Sublist (source x kv l r) := by
  apply List.Sublist.append (.refl _)
  cases x.found
  · exact .refl _
  · exact .cons _ (.refl _)

private theorem add {α : Type} {l r : List α} {x : α} {p : α → Prop}
    (before : ∀ y, y ∈ l ++ r → p y) (ok : p x) :
    ∀ y, y ∈ l ++ x :: r → p y := by
  intro y mem
  cases List.mem_append.mp mem with
  | inl left => exact before _ (List.mem_append.mpr (.inl left))
  | inr right =>
    cases List.mem_cons.mp right with
    | inl eq => exact eq.symm ▸ ok
    | inr rest => exact before _ (List.mem_append.mpr (.inr rest))

private theorem width {w : Option Nat} {k : Bytes} {l r : List Bytes}
    (before : Width w (l ++ r)) (ok : LeafEdit.accepts w k) :
    Width w (l ++ k :: r) :=
  add (p := LeafEdit.accepts w) before ok

theorem fit (h : Base a d s (source x kv l r)) (pairs : Pairs (source x kv l r))
    (gap : LeafEdit.gap a.c l r a.k) : Fit a.c (update a l r) := by
  have sub := old x kv l r
  let ⟨_, limit, order, keys, vals, _⟩ := h.valid
  have key := Finish.inherited keys (sub.map Prod.fst)
  have val := Finish.inherited vals (sub.map Prod.snd)
  rw [List.map_append] at key val
  refine ⟨?_, ?_, ?_, LeafEdit.insert_order (order.sublist sub) gap, ?_, ?_⟩
  · have len := Nat.lt_of_le_of_lt sub.length_le limit
    rw [List.length_append] at len
    rw [update, List.length_append, List.length_cons]
    exact Nat.le_trans len (by decide)
  · have pos : 0 < (update a l r).length := by
      rw [update, List.length_append, List.length_cons]
      exact Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_add_left _ _)
    exact List.length_pos_iff.mp pos
  · exact add (p := fun e : Entry => e.1.length + e.2.length ≤ storedLimit)
      (fun y hy => pairs y (sub.subset hy))
      (Nat.le_trans h.input.2.2.2 (by decide))
  · rw [update, List.map_append, List.map_cons]
    exact width key h.input.1
  · rw [update, List.map_append, List.map_cons]
    exact width val h.input.2.1

theorem countRows (h : Safe a (source x kv l r)) (pos : l.length = x.i) :
    advance x + r.length = n a := by
  rw [h.2.2.1, source, List.length_append, pos, advance]
  cases x.found
  · rfl
  · exact Nat.add_right_comm _ 1 _

end TreeFlow.Rebuild
