-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RelocFrame
import RelocLayout

namespace Reloc
open Spec

variable {c : Config} {s : Store} {r : Plan} {h : Nat} {t v : View}
    {vs : List View} {p : Page} {z : Memory} {d : Nat} {bs : Bytes}

theorem rootData (tree : WellFormedTree c s h t) :
    t.root.valid ∧ ∃ bs, s t.root = some bs ∧ bs.length = extent c t.root := by
  cases h with
  | zero =>
    obtain ⟨valid, _, read, size⟩ := leafData tree.2
    exact ⟨valid, _, read, size⟩
  | succ h =>
    obtain ⟨_, _, _, branch, _, _, _, _, kids⟩ := tree
    obtain ⟨valid, _, _, read, size⟩ := branchData branch (Decode.roots kids)
    exact ⟨valid, _, read, size⟩

theorem inside (child : v ∈ vs) (member : p ∈ v.pages) :
    p ∈ vs.flatMap View.pages := by
  induction child with
  | head => exact List.mem_append_left _ member
  | tail _ _ ih => exact List.mem_append_right _ ih

theorem subview (member : p ∈ vs.flatMap View.pages) :
    ∃ v, v ∈ vs ∧ p ∈ v.pages := by
  induction vs with
  | nil => cases member
  | cons v vs ih =>
    rcases List.mem_append.mp member with h | h
    · exact ⟨_, .head _, h⟩
    · obtain ⟨u, hu, hp⟩ := ih h
      exact ⟨u, .tail _ hu, hp⟩

theorem memberRoots (child : v ∈ vs) : v.root ∈ vs.map View.root := by
  induction child with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem ofRoots (hp : p ∈ vs.map View.root) :
    ∃ v, v ∈ vs ∧ v.root = p := by
  induction vs with
  | nil => cases hp
  | cons v vs ih =>
    rcases List.mem_cons.mp hp with h | h
    · exact ⟨_, .head _, h.symm⟩
    · obtain ⟨u, hu, eq⟩ := ih h
      exact ⟨u, .tail _ hu, eq⟩

theorem validPages (tree : WellFormedTree c s h t) :
    ∀ p, p ∈ t.pages → p.valid := by
  induction h generalizing t with
  | zero =>
    intro p member
    unfold View.pages at member
    rw [tree.1] at member
    rw [List.eq_of_mem_singleton member]
    exact (rootData tree).1
  | succ h ih =>
    intro p member
    rcases List.mem_cons.mp member with eq | down
    · rw [eq]; exact (rootData tree).1
    obtain ⟨vs, _, _, _, _, _, below, _, kids⟩ := tree
    rw [below] at down
    obtain ⟨v, hv, hp⟩ := subview down
    exact ih (kids v hv) _ hp

theorem pairs (tree : WellFormedTree c s h t) : t.pages.Pairwise separate :=
  (Tree.tree_laws _ _ _ _ tree).2.2.1

theorem skippedImage (tree : WellFormedTree c s h t)
    (quiet : Agrees r t.below (initial s) z) (skip : selected r z t.root = none)
    (read : s t.root = some bs) :
    Copied (address r z) bs (some bs) ∧ Slots r z t.root bs bs := by
  cases h with
  | zero =>
    obtain ⟨_, _, eq, _⟩ := leafData tree.2
    cases read.symm.trans eq
    exact ⟨rfl, fun bad => nomatch bad⟩
  | succ _ =>
    obtain ⟨_, _, _, branch, _, _, below, _, kids⟩ := tree
    obtain ⟨_, b, roots, eq, _⟩ := branchData branch (Decode.roots kids)
    cases read.symm.trans eq
    have zero : ∀ q, q ∈ b.ps → (z q).reads = 0 := by
      intro q member
      rw [roots] at member
      obtain ⟨v, hv, e⟩ := ofRoots member
      rw [← e, quiet _ (Or.inl (by rw [below]; exact inside hv (.head _)))]
      rfl
    have copy := b.copied (r := r) (m := z)
    have slots := b.slots (p := t.root) (r := r) (m := z) (by rw [skip]; exact zero)
    rw [b.unchanged zero] at copy slots
    exact ⟨copy, slots⟩

theorem skippedRoot (tree : WellFormedTree c s h t)
    (quiet : Agrees r t.below (initial s) z)
    (old : z t.root = ⟨s t.root, d, 0, 0, 0⟩)
    (once : d ≤ 1) (miss : d = 1 → r.request t.root = none)
    (unused : ∀ q, r.request t.root = some q → z q = initial s q) :
    PageResult r s z t.root := by
  have rd : (z t.root).reads = d := congrArg Cell.reads old
  have skip : selected r z t.root = none := by
    rw [selected, rd]
    split
    · exact miss (by assumption)
    · rfl
  refine ⟨rd.symm ▸ once, ?_, ?_, ?_⟩
  · rw [skip, rd]
    exact old
  · intro q req
    have ne : d ≠ 1 := fun e => nomatch req.symm.trans (miss e)
    rw [rd, ite_eq_right ne]
    exact unused q req
  · intro raw read
    have same : address r z t.root = t.root := by rw [address, skip]; rfl
    have data : store z t.root = some raw := by
      rw [store, old]
      exact read
    obtain ⟨copy, slots⟩ := skippedImage tree quiet skip read
    rw [same, data]
    exact ⟨copy, raw, rfl, slots⟩

-- Below an unmapped root even requested grandchildren keep the old
-- address. Unused reservations retain the original allocation contents.
theorem skipped (tree : WellFormedTree c s h t)
    (quiet : Agrees r t.below (initial s) z)
    (old : z t.root = ⟨s t.root, d, 0, 0, 0⟩)
    (once : d ≤ 1) (miss : d = 1 → r.request t.root = none)
    (unused : ∀ q, r.request t.root = some q → z q = initial s q) :
    ∀ p, p ∈ t.pages → PageResult r s z p := by
  induction h generalizing t d <;> intro p member <;>
    rcases List.mem_cons.mp member with eq | down
  · rw [eq]
    exact skippedRoot tree quiet old once miss unused
  · rw [tree.1] at down
    cases down
  · rw [eq]
    exact skippedRoot tree quiet old once miss unused
  · rename_i _ ih
    obtain ⟨_, _, _, _, _, _, below, _, kids⟩ := tree
    rw [below] at down quiet
    obtain ⟨v, hv, hp⟩ := subview down
    refine ih (kids v hv) ?_ (quiet _ (Or.inl (inside hv (.head _))))
      (Nat.zero_le _) (fun e => nomatch e) ?_ _ hp
    · intro q hq
      apply quiet
      rcases hq with hq | ⟨a, ha, req⟩
      · exact Or.inl (inside hv (.tail _ hq))
      · exact Or.inr ⟨a, inside hv (.tail _ ha), req⟩
    · exact fun _ req => quiet _ (Or.inr ⟨_, inside hv (.head _), req⟩)

end Reloc
