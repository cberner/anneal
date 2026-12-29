-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FeedProgressSpec
import UpdateProbe
import EntryPrimitive
import DeleteNeighbor

namespace Update.Feed
open Spec TreeFlow TreeEdit PageLog
open Direct.Primitive (leafAt branchAt)

variable {c : Config} {cmp : Compare} {d : Directory} {s : Store}
  {h i : Nat} {v : View} {xs : List Entry} {hit : Bool} {k : Bytes}

theorem requested {α β : Type} (x : α) (next : α → Direct.Primitive.Action β)
    (post : β → Prop) : demand (some x) next post ↔ next x post :=
  ⟨fun h => h _ rfl, fun h _ same => Option.some.inj same ▸ h⟩

-- Read the count and offsets in the validated page bytes. The slots
-- below exist before we know whether a controller can publish a write.
theorem leafSlot (order : KeyOrder c cmp) (present : Present c s d)
    (image : Image c d 0 v) (f : Supply) (k : Bytes) :
    ∃ page i hit, s v.root = some page ∧ leafAt d v.root = some v.rows ∧
      (f.input c cmp).seek v.root page k false = some (i, hit) ∧
      Located c (v.rows.map Prod.fst) k i hit ∧
      lookup k v.rows = (if hit then v.rows[i]?.map Prod.snd else none) := by
  have loc := image.2
  have base : Spec.leaf c s v.root v.rows := present _ _ loc
  obtain ⟨page, read, full⟩ := Fields.leaf_fields base
  obtain ⟨i, hit, run, old⟩ := (Point.routing false order).1 page _ full base.2.2.1 k
  obtain ⟨_, visits, _⟩ := run.2.2.1
  refine ⟨page, i, hit, read, ?_, ?_, run.1, old⟩
  · rw [leafAt, loc]
  · change probe c cmp k page false = _
    rw [probe, full.header.count.read]
    exact Point.checkedSample visits

theorem branchSlot (order : KeyOrder c cmp) (present : Present c s d)
    (image : Image c d (h + 1) v) (f : Supply) (k : Bytes) :
    ∃ page ps ks i hit child, s v.root = some page ∧
      branchAt d v.root = some (ps, ks) ∧
      (f.input c cmp).seek v.root page k true = some (i, hit) ∧
      Located c ks k i hit ∧ ps[i]? = some (View.root child) ∧
      Image c d h child ∧ (∀ p, p ∈ child.pages → p ∈ v.pages) ∧
      lookup k v.rows = lookup k child.rows := by
  obtain ⟨vs, ks, loc, part, rows, below, sub⟩ := image
  obtain ⟨valid, used, base⟩ := present _ _ loc
  obtain ⟨page, read, full⟩ := Fields.branch_fields base valid
  have live : Spec.live vs := fun u m => (sub _ m).nonempty present
  obtain ⟨i, hit, u, index, run, old⟩ :=
    (Point.routing false order).2 v.root _ _ _ used full part live k
  have child := List.mem_of_getElem? index
  obtain ⟨_, visits, _⟩ := run.2.2.2.2
  refine ⟨page, vs.map View.root, ks, i, hit, u, read, ?_, ?_, run.1, ?_,
    sub u child, fun p m => childPage below child m, ?_⟩
  · rw [branchAt, loc]
  · change probe c cmp k page true = _
    rw [probe, full.header.count.read]
    exact Point.checkedSample visits
  · rw [List.getElem?_map, index]; rfl
  · rw [rows]
    exact old

theorem below (limits : Reach.Limits d v) {child : View}
    (inside : ∀ p, p ∈ child.pages → p ∈ v.pages) : Reach.Limits d child :=
  fun p atChild => limits p (inside p atChild)

theorem readable (order : KeyOrder c cmp) (present : Present c s d)
    (image : Image c d h v) (f : Supply) : ∃ page, s v.root = some page := by
  cases h with
  | zero =>
    obtain ⟨page, _, _, read, _⟩ := leafSlot order present image f []
    exact ⟨page, read⟩
  | succ _ =>
    obtain ⟨page, _, _, _, _, _, read, _⟩ := branchSlot order present image f []
    exact ⟨page, read⟩

theorem indexHit (loc : Located c (xs.map Prod.fst) k i true) :
    ∃ value, xs[i]? = some (k, value) := by
  have eq := loc.2.1.mp rfl
  rw [List.getElem?_map] at eq
  cases read : xs[i]? with
  | none => rw [read] at eq; cases eq
  | some row =>
    rw [read] at eq
    exact ⟨row.2, by rw [← Option.some.inj eq]⟩

theorem left (loc : Located c (xs.map Prod.fst) k i hit) :
    ∀ x, x ∈ xs.take i → c.lt x.1 k := by
  intro x mem
  obtain ⟨j, found⟩ := List.getElem?_of_mem mem
  rw [List.getElem?_take] at found
  split at found
  next lt =>
    exact loc.2.2.1 j x.1 (by rw [List.getElem?_map, found]; rfl) lt
  next => cases found

theorem right (loc : Located c (xs.map Prod.fst) k i hit) :
    ∀ x, x ∈ (if hit then (xs.drop i).tail else xs.drop i) → c.lt k x.1 := by
  intro x mem
  obtain ⟨j, found⟩ := List.getElem?_of_mem mem
  cases hit with
  | true =>
    rw [ite_eq_left rfl, List.getElem?_tail, List.getElem?_drop] at found
    have lt : i < i + (j + 1) := Nat.lt_add_of_pos_right (Nat.succ_pos _)
    cases loc.2.2.2 _ x.1 (by rw [List.getElem?_map, found]; rfl) (Nat.le_of_lt lt) with
    | inl same => exact False.elim (Nat.ne_of_lt lt same.2)
    | inr ok => exact ok
  | false =>
    rw [ite_eq_right (by decide : ¬false = true), List.getElem?_drop] at found
    have key : (xs.map Prod.fst)[i + j]? = some x.1 := by
      rw [List.getElem?_map, found]; rfl
    cases loc.2.2.2 _ x.1 key (Nat.le_add_right i j) with
    | inl same =>
      rw [← same.2, same.1] at key
      cases loc.2.1.mpr key
    | inr ok => exact ok

end Update.Feed
