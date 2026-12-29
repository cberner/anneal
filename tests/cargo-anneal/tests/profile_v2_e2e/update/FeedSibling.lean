-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FeedGrowth

namespace Update.Feed
open Spec TreeFlow PageLog TreeEdit TreeFlow.Repair TreeFlow.RemovePath

variable {c : Config} {cmp : Compare} {d : Directory} {s : Store}
    {h : Nat} {v u : View} {w : Parent}

private theorem sameTree (order : KeyOrder c cmp) (base : Inputs c d s)
    (a : Image c d h v) (b : Image c d h u) (same : v.root = u.root) : v = u := by
  have read := fun y (t : Image c d h y) =>
    ((Decode.law.2.2 _ _ _ _ (t.tree order base)).1 (h + 1)).trans
      (ite_eq_left (Nat.lt_succ_self h))
  have lhs := read _ a
  rw [same] at lhs
  exact Option.some.inj (lhs.symm.trans (read _ b))

-- A different index refers to a retained subtree, even if a child was
-- selected by a shortened separator which is absent from both leaves.
private theorem otherIndex {i : Nat} {p : Page} {slot : TreeEdit.Slot}
    (miss : i ≠ slot.l.length) (atPage : slot.pages[i]? = some p) :
    ∃ y, y ∈ slot.l ++ slot.r ∧ y.root = p := by
  rw [Slot.pages, List.getElem?_map, Slot.views] at atPage
  by_cases lt : i < slot.l.length
  · rw [List.getElem?_append_left lt] at atPage
    cases row : slot.l[i]? with
    | none => rw [row] at atPage; cases atPage
    | some y =>
      rw [row] at atPage
      exact ⟨y, List.mem_append.mpr (.inl (List.mem_of_getElem? row)),
        Option.some.inj atPage⟩
  · have le := Nat.le_of_not_lt lt
    rw [List.getElem?_append_right le] at atPage
    cases idx : i - slot.l.length with
    | zero => exact False.elim (miss (Nat.le_antisymm (Nat.le_of_sub_eq_zero idx) le))
    | succ j =>
      rw [idx, List.getElem?_cons_succ] at atPage
      cases row : slot.r[j]? with
      | none => rw [row] at atPage; cases atPage
      | some y =>
        rw [row] at atPage
        exact ⟨y, List.mem_append.mpr (.inr (List.mem_of_getElem? row)),
          Option.some.inj atPage⟩

structure Neighbor (c : Config) (d : Directory) (h : Nat)
    (v u : View) (w : Parent) : Prop where
  other : Other w d u.pages
  present : peer w ∈ v.pages
  ordered : ∀ ys, d (peer w) = some (.leaf ys) → Spec.ordered c (inOrder w u.rows ys)

theorem neighbor (order : KeyOrder w.c cmp) (base : Inputs w.c d s)
    (image : Image w.c d (h + 1) v) (sub : Image w.c d h u)
    (root : w.parent = v.root) (loc : d v.root = some (.branch w.a.ps w.a.ks))
    (atChild : w.a.ps[w.i]? = some u.root) : Neighbor w.c d h v u w := by
  have data := base.2.2
  have safe : Safe w.c d [] (h + 1) v :=
    ⟨image, (fun _ _ bad => nomatch bad), image.nonempty data⟩
  obtain ⟨n, f, depth, frame, pages, keys, index, target⟩ :=
    focus safe order base loc atChild
  cases Nat.succ.inj depth
  have same := sameTree order base frame.child.image sub target
  subst u
  have link : Link f w f.v.root := ⟨index, pages, keys, rfl⟩
  obtain ⟨_, _, opened⟩ := data _ _ loc
  have count : 2 ≤ w.n := by
    unfold Parent.n
    rw [opened.2.2.1]
    exact Nat.succ_le_succ (List.length_pos_iff.mpr opened.1)
  obtain ⟨z, next⟩ := link.beside frame count
  have retained := Slot.other next.member
  have before := frame.children z.other retained
  constructor
  · intro i p notChosen atPage
    rw [← pages] at atPage
    have different : i ≠ f.l.length := by rw [frame.left, index]; exact notChosen
    obtain ⟨y, mem, rfl⟩ := otherIndex different atPage
    have child := (frame.children y (Slot.other mem)).image
    refine ⟨child.atRoot, ?_, frame.off order data mem (List.Mem.head _)⟩
    rw [root]
    intro eq
    exact image.noBack child data (eq ▸ List.Mem.head _)
  · rw [next.number]
    exact frame.lift retained (List.Mem.head _)
  · intro ys read
    rw [next.number] at read
    rw [← (before.image.ofLeaf read).2]
    have asc := frame.asc
    rw [frame.rows, next.rows] at asc
    exact List.Pairwise.sublist (List.sublist_append_right _ _)
      (List.Pairwise.sublist (List.sublist_append_left _ _) asc)

end Update.Feed
