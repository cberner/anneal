-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TreeInterval

namespace TreeEdit
open Spec PageLog TreeFlow TreeFlow.Repair TreeFlow.RemovePath

structure Span where
  l : List View
  other : View
  r : List View
  lo : List Bytes
  hi : List Bytes

def inOrder {α : Type} (w : Parent) (xs ys : List α) :=
  if w.i < w.neighbor then xs ++ ys else ys ++ xs

-- The two slots are consecutive. Their internal separator is the one
-- at the lower index. The vectors on either side do not participate.
structure Beside (f : Slot) (w : Parent) (b : Span) : Prop where
  number : peer w = b.other.root
  member : b.other ∈ f.l ++ f.r
  low : w.low = b.l.length
  high : w.high = b.l.length + 1
  before : b.l.length = b.lo.length
  after : b.r.length = b.hi.length
  views : f.views = b.l ++ (inOrder w [f.v] [b.other] ++ b.r)
  keys : f.keys = b.lo ++ (w.key w.low :: b.hi)
  rest : ∀ v, v ∈ b.l ++ b.r → v ∈ f.l ++ f.r
  rows : ∀ xs, f.surround xs =
    contents b.l ++ inOrder w xs b.other.rows ++ contents b.r

variable {f : Slot} {w : Parent} {p : Page} {t : View}
  {d e : Directory} {pins : List Page} {h : Nat} {b : Span}

theorem Link.beside (a : Link f w p) (openPage : f.Open w.c d pins h t)
    (count : 2 ≤ w.n) : ∃ b, Beside f w b := by
  have n := a.size openPage
  have left := openPage.left
  have right := openPage.right
  have atI := a.index
  by_cases first : w.i = 0
  · have nil : f.lo = [] := List.eq_nil_of_length_eq_zero (atI.trans first)
    have empty : f.l = [] := List.eq_nil_of_length_eq_zero (left.trans (atI.trans first))
    have more : f.hi ≠ [] := by
      intro bad
      rw [n, nil, bad] at count
      exact (by decide : ¬2 ≤ 0 + 0 + 1) count
    obtain ⟨k, ks, keys⟩ := List.exists_cons_of_ne_nil more
    obtain ⟨u, us, tail⟩ := List.exists_cons_of_ne_nil
      (show f.r ≠ [] from fun bad => more
        (List.eq_nil_of_length_eq_zero (right.symm.trans (congrArg List.length bad))))
    have index : w.neighbor = 1 := ite_eq_left first
    have front : w.i < w.neighbor := by rw [first, index]; decide
    have low : w.low = 0 := (Nat.min_eq_left (Nat.le_of_lt front)).trans first
    have high : w.high = 1 := (Nat.max_eq_right (Nat.le_of_lt front)).trans index
    rw [tail, keys] at right
    refine ⟨⟨[], u, us, [], ks⟩, ⟨?_, ?_, low, high, rfl, Nat.succ.inj right,
      ?_, ?_, ?_, ?_⟩⟩
    · rw [peer, Parent.number, ← a.pages, Slot.pages, Slot.views, empty, tail, index]
      rfl
    · rw [tail]; exact List.mem_append_right _ (.head _)
    · rw [Slot.views, empty, tail, inOrder, ite_eq_left front]; rfl
    · rw [Slot.keys, nil, keys, Parent.key, ← a.keys, Slot.keys, nil, keys, low]
      rfl
    · intro v m
      rw [tail]
      exact List.mem_append_right _ (.tail _ m)
    · intro xs
      rw [Slot.surround, empty, tail, Tree.contents_cons, inOrder, ite_eq_left front]
      simp only [List.append_assoc]
  · have prev : f.lo ≠ [] := fun bad => first
      (atI.symm.trans (congrArg List.length bad))
    obtain ⟨ks, k, keys⟩ := lastItem prev
    obtain ⟨vs, u, tail⟩ := lastItem (show f.l ≠ [] from fun bad => prev
      (List.eq_nil_of_length_eq_zero (left.symm.trans (congrArg List.length bad))))
    rw [tail, keys, List.length_append, List.length_append] at left
    have size : vs.length = ks.length := Nat.succ.inj left
    have pos : w.i = vs.length + 1 := by
      rw [← atI, keys, List.length_append, size]; rfl
    have idx : w.neighbor = vs.length := by
      rw [Parent.neighbor, ite_eq_right first, pos, Nat.add_sub_cancel]
    have lt : w.neighbor < w.i := by rw [idx, pos]; exact Nat.lt_succ_self _
    have back := Nat.not_lt_of_ge (Nat.le_of_lt lt)
    have low : w.low = vs.length := (Nat.min_eq_right (Nat.le_of_lt lt)).trans idx
    have high : w.high = vs.length + 1 := (Nat.max_eq_left (Nat.le_of_lt lt)).trans pos
    refine ⟨⟨vs, u, f.r, ks, f.hi⟩, ⟨?_, ?_, low, high, size, right,
      ?_, ?_, ?_, ?_⟩⟩
    · rw [peer, Parent.number, ← a.pages, Slot.pages, Slot.views, tail,
        List.append_assoc, List.map_append, idx, List.getElem?_append_right
          (Nat.le_of_eq (List.length_map _)), List.length_map, Nat.sub_self]
      rfl
    · rw [tail]; exact List.mem_append_left _ (List.mem_append_right _ (.head _))
    · rw [Slot.views, tail, List.append_assoc, inOrder, ite_eq_right back]; rfl
    · have eq : w.key w.low = k := by
        rw [Parent.key, ← a.keys, Slot.keys, keys, List.append_assoc, low, size,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      rw [Slot.keys, keys, List.append_assoc, eq]; rfl
    · intro v m
      rw [tail]
      exact List.mem_append.mpr ((List.mem_append.mp m).imp_left
        (List.mem_append_left _))
    · intro xs
      rw [Slot.surround, tail, Tree.contents_append, Tree.contents_one,
        inOrder, ite_eq_right back]
      simp only [List.append_assoc]

end TreeEdit
