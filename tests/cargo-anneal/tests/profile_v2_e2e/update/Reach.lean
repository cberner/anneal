-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReachSpec
import TreeImage
import Init.Data.List.Lemmas

namespace Update.Reach
open Spec TreeEdit PageLog BuilderBudget

variable {c : Config} {cmp : Compare} {pick : Separator} {p : Page}
  {d : Directory} {s : Store} {h : Nat} {t : View} {log xs : List Entry}

private theorem contains (k : Bytes) (next : Option Bytes) (x : Entry)
    (live : x ∈ edit cmp k next xs) :
    x ∈ xs ∨ ∃ v, next = some v ∧ x = (k, v) := by
  have add (ys : List Entry) (inside : x ∈ changeValue k next ys) :
      x ∈ ys ∨ ∃ v, next = some v ∧ x = (k, v) := by
    cases next with
    | none => exact Or.inl inside
    | some v =>
      cases List.mem_cons.mp inside with
      | inl eq => exact Or.inr ⟨v, rfl, eq⟩
      | inr mem => exact Or.inl mem
  induction xs with
  | nil => exact add [] live
  | cons a ys ih =>
    rw [edit] at live
    cases eq : cmp k a.1 with
    | less =>
      rw [eq] at live
      exact add (a :: ys) live
    | equal =>
      rw [eq] at live
      exact (add ys live).imp_left (List.Mem.tail _)
    | greater =>
      rw [eq] at live
      cases List.mem_cons.mp live with
      | inl same => exact Or.inl (List.mem_cons.mpr (Or.inl same))
      | inr rest => exact (ih rest).imp_left (List.Mem.tail _)

private theorem logged (hist : History c cmp log xs) (x : Entry)
    (live : x ∈ xs) : x ∈ log := by
  induction hist with
  | empty => cases live
  | @write log xs k v prev size ih =>
    rcases contains k _ x live with old | ⟨w, eq, rfl⟩
    · exact List.Mem.tail _ (ih old)
    · cases eq
      exact List.Mem.head _
  | erase prev k ih =>
    rcases contains k _ x live with old | ⟨w, eq, _⟩
    · exact ih old
    · cases eq

private theorem checked (hist : History c cmp log xs) (x : Entry)
    (used : x ∈ log) : Accepted c x.1 x.2 := by
  induction hist with
  | empty => cases used
  | write prev size ih =>
    cases used with
    | head => exact size
    | tail _ mem => exact ih mem
  | erase _ _ ih => exact ih used

theorem leafRows (image : Image c d h t) (page : p ∈ t.pages)
    (loc : d p = some (.leaf xs)) (x : Entry) (here : x ∈ xs) :
    x ∈ t.rows := by
  induction h generalizing t with
  | zero =>
    rw [View.pages, image.1] at page
    cases List.eq_of_mem_singleton page
    rw [(image.ofLeaf loc).2]
    exact here
  | succ h ih =>
    obtain ⟨vs, _, root, _, rows, below, sub⟩ := image
    cases page with
    | head => cases root.symm.trans loc
    | tail _ mem =>
      rw [below] at mem
      obtain ⟨child, live, path⟩ := Tree.member.mp mem
      rw [rows]
      exact Tree.member.mpr ⟨child, live, ih (sub child live) path⟩

private theorem column (f : Entry → Bytes) {x : Entry} (live : x ∈ xs) :
    f x ∈ xs.map f := by
  induction live with
  | head => exact List.Mem.head _
  | tail _ _ ih => exact List.Mem.tail _ ih

private theorem fixed {width : Option Nat} {start : Nat} {vs : List Bytes}
    (sz : width = some 8) (fits : fitsColumn width start vs) :
    ∀ v, v ∈ vs → v.length = 8 := by
  rw [sz] at fits
  exact fits

theorem law : Law := by
  refine ⟨?_, ?_, ?_⟩
  · intro c cmp log s h before k next old db l after hist change
    rw [change.exactRows]
    cases next with
    | none => exact .erase hist k
    | some v => exact fun size => .write hist size
  · intro c d s h t tree key val p _
    have valid := tree.1.2.2
    constructor
    · intro xs loc x live
      have placed := (valid _ _ loc).2.2.2
      have a := fixed key placed.1 _ (column _ live)
      have b := fixed val placed.2.1 _ (column _ live)
      rw [a, b]
      decide
    · intro ps ks loc k live
      obtain ⟨_, _, branch⟩ := valid _ _ loc
      rw [fixed key branch.2.2.2.1 k live]
      decide
  · intro c cmp pick log d s h t tree separates hist source p page
    constructor
    · intro xs loc x live
      have ok := checked hist x (logged hist x (leafRows tree.image page loc x live))
      exact Nat.le_trans ok.1.2.2.2 (by decide)
    · intro ps ks loc k live
      have origin := source p page _ _ loc k live
      clear live
      induction origin with
      | key used => exact (checked hist _ used).1.2.2.1
      | cut left lt ih => exact Nat.le_trans (separates _ _ lt).2.2.1 ih

end Update.Reach
