-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BulkRouteSpec
import EraseReads

namespace EraseRoute.Bulk.Args
open Spec Dispatch LeafErase

structure Bounds (a : Args) : Prop where
  safe : Safe false a.c a.n a.limit a.ds a.page
  small : a.page.length < 2 ^ 63
  has : 0 < a.ds.length
  someLeft : a.ds.length < a.n
  sorted : a.ds.Pairwise (fun d e => d.index < e.index)
  indices : ∀ d, d ∈ a.ds → d.index < a.n

private theorem contains {d : Removal} {ds : List Removal} (h : d ∈ ds) :
    d.index ∈ ds.map Removal.index := by
  induction h with
  | head => exact .head _
  | tail a _ ih => exact .tail a.index ih

private theorem sorted {ds : List Removal}
    (h : (ds.map Removal.index).Pairwise (fun i j => i < j)) :
    ds.Pairwise (fun d e => d.index < e.index) := by
  induction ds with
  | nil => exact .nil
  | cons d ds ih =>
    cases h with
    | cons lower rest => exact .cons (fun e mem => lower _ (contains mem)) (ih rest)

theorem bound : OnSelection Bounds := by
  intro c s p xs page ids h hp small legal pos left
  have cut := (plan_ranges c xs ids).1
  have valid : Legal xs.length ((plan c xs ids).map Removal.index) := by
    rw [cut]
    exact legal
  refine ⟨(erase false h hp legal).1, small, ?_, ?_, ?_, ?_⟩
  · unfold formed
    rw [plan_length]
    exact pos
  · unfold formed
    rw [plan_length]
    exact left
  · exact sorted valid.1
  · intro d mem
    exact valid.2 _ (contains mem)

theorem Bounds.fit {a : Args} (h : Bounds a) :
    a.pointer + total Removal.key a.ds + total Removal.value a.ds < 2 ^ 63 :=
  Nat.lt_of_le_of_lt (h.safe.shift_bound (Nat.le_refl _)) h.small

theorem Bounds.limit {a : Args} (h : Bounds a) : a.n < 2 ^ 64 :=
  Nat.lt_trans h.safe.2.1 (by decide)

theorem indicesFit (a : Args) :
    a.ids.length = a.ds.length := List.length_map _

theorem Bounds.pairs {a : Args} (h : Bounds a) : ordered a.ds := by
  refine ⟨h.sorted, ?_⟩
  intro d e _ _ _
  exact .check rfl (by decide : 0 < 2) (.check rfl (by decide : 1 < 2) (.done rfl rfl))

theorem Bounds.last {a : Args} (h : Bounds a) :
    ∃ i, a.ids.getLast? = some (.word i) ∧ i < a.n := by
  have nonempty : a.ds ≠ [] := by
    intro eq
    have pos := h.has
    rw [eq] at pos
    contradiction
  let d := a.ds.getLast nonempty
  refine ⟨d.index, ?_, h.indices d (List.getLast_mem _)⟩
  unfold ids
  rw [List.getLast?_map, List.getLast?_eq_some_getLast nonempty]
  rfl

end EraseRoute.Bulk.Args
