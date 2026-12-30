-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SpliceForest

namespace TreeEdit.Flush
open Spec PageLog TreeFlow SpliceRun Splice

variable {c : Config} {s : Store} {d : Directory} {h height : Nat}
  {top t u v : View} {fs : List Frame} {a : Frame} {pins : List Page}
  {l r : List View} {earlier later : List Entry} {cmp : Compare}

theorem subtrees (base : RemovePath.Inputs c d s)
    (parent : Safe c d pins (h + 1) t)
    (below : t.below = (l ++ v :: r).flatMap View.pages)
    (old : ∀ u, u ∈ l ++ v :: r → WellFormedTree c s h u)
    (m : u ∈ l ++ v :: r) :
    Safe c d (t.root :: pins) h u := by
  have init : Starts c d s h u :=
    ⟨base, old _ m, fun p hp => parent.image.tracked p (childPage below m hp)⟩
  exact Safe.pin ⟨init.image, fun p hp => parent.free p (childPage below m hp),
    (Tree.tree_laws _ _ _ _ init.2.1).1⟩
    (parent.image.noBack init.image base.2.2)

-- Read the saved stack from the root. Each protected ancestor sits
-- strictly above the current subtree, including all its descendants.
theorem Saved.focus (path : Saved c s height top h v fs earlier later)
    (init : Starts c d s height top) :
    Safe c d (visited fs) h v ∧ top.rows = earlier ++ v.rows ++ later := by
  induction path with
  | root =>
    refine ⟨⟨init.image, (fun _ _ m => nomatch m),
      (Tree.tree_laws _ _ _ _ init.2.1).1⟩, ?_⟩
    rw [List.nil_append, List.append_nil]
  | child a l v r up parent _ _ rows below _ old _ ih =>
    have child := subtrees init.1 ih.1 below old (u := v)
      (List.mem_append_right _ (.head _))
    rw [parent] at child
    refine ⟨child, ?_⟩
    simp only [ih.2, rows, List.append_assoc]

structure Aligned (a : Frame) (f : Slot) : Prop where
  slot : f.l.length = a.p.i
  links : f.pages = a.p.a.ps
  bounds : f.keys = a.p.a.ks

theorem atSlot (ord : KeyOrder c cmp) (base : RemovePath.Inputs c d s)
    (safe : Safe c d pins (h + 1) t) (loc : a.p.Live d s)
    (parent : t.root = a.p.parent) (slot : l.length = a.p.i)
    (links : (l ++ v :: r).map View.root = a.p.a.ps)
    (rows : t.rows = contents l ++ v.rows ++ contents r)
    (below : t.below = (l ++ v :: r).flatMap View.pages)
    (part : Partition c (l ++ v :: r) a.p.a.ks)
    (old : ∀ u, u ∈ l ++ v :: r → WellFormedTree c s h u) :
    ∃ lo hi, let f : Slot := ⟨l, v, r, lo, hi⟩
      Aligned a f ∧ f.Open c d pins h t := by
  have len := arity part
  rw [List.length_append, List.length_cons, ← Nat.add_assoc] at len
  have eq := Nat.succ.inj len
  have left := List.length_take_of_le (Nat.le.intro eq)
  have right : (a.p.a.ks.drop l.length).length = r.length := by
    rw [List.length_drop, ← eq, Nat.add_sub_cancel_left]
  have asc := (Tree.tree_laws _ _ _ _ (safe.image.tree ord base)).2.1 ord.trans
  let f : Slot := ⟨l, v, r, a.p.a.ks.take l.length, a.p.a.ks.drop l.length⟩
  have aligned : Aligned a f := ⟨slot, links, List.take_append_drop _ _⟩
  refine ⟨_, _, aligned, ?_, left.symm, right.symm, ?_, rows, below,
    fun _ m => subtrees base safe below old m, asc⟩
  · rw [aligned.links, aligned.bounds, parent]
    exact loc.2.2.2.1
  · rw [aligned.bounds]
    exact part

-- At a slot the footprint consists of path pages above it, its
-- parent and pages inside the one subtree being replaced.
def Inside (ids : List Page) (v : View) (pins : List Page) :=
  ∀ p, p ∈ ids → p ∈ v.pages ∨ p ∈ pins

theorem siblings {ids : List Page} {rs : List Request} {f : Slot}
    (ord : KeyOrder c cmp) (data : Present c s d)
    (slot : f.Open c d pins h t) (protect : Cascade.Protect d rs ids)
    (inside : Inside ids f.v (t.root :: pins)) :
    f.Kept c (final d rs) [] h ∧ Inside ids t pins := by
  constructor
  · intro u m
    have safe := slot.children _ (Slot.other m)
    refine safe.move ?_ (fun _ _ mem => nomatch mem)
    intro p hp
    let ⟨n, loc⟩ := safe.image.tracked _ hp
    exact SpliceRun.preserved (protect _ _ loc fun bad =>
      (inside _ bad).elim (slot.off ord data m hp) (safe.free _ hp))
  · intro p m
    cases inside p m with
    | inl child => exact .inl (slot.above child)
    | inr above =>
      cases above with
      | head => exact .inl (.head _)
      | tail _ mem => exact .inr mem

end TreeEdit.Flush
