-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TreeSplice

namespace TreeEdit
open Spec PageLog TreeFlow TreeFlow.Cascade

-- Split the old branch at the child selected by its reader. There is
-- one key per slot on each side and none for the selected child.
structure Slot where
  l : List View
  v : View
  r : List View
  lo : List Bytes
  hi : List Bytes

namespace Slot

def views (f : Slot) := f.l ++ f.v :: f.r
def keys (f : Slot) := f.lo ++ f.hi
def pages (f : Slot) := f.views.map View.root
noncomputable def surround (f : Slot) (xs : List Entry) :=
  contents f.l ++ xs ++ contents f.r

structure Open (f : Slot) (c : Config) (d : Directory)
    (pins : List Page) (h : Nat) (t : View) : Prop where
  root : d t.root = some (.branch f.pages f.keys)
  left : f.l.length = f.lo.length
  right : f.r.length = f.hi.length
  part : Partition c f.views f.keys
  rows : t.rows = f.surround f.v.rows
  below : t.below = f.views.flatMap View.pages
  children : ∀ v, v ∈ f.views → Safe c d (t.root :: pins) h v
  asc : ordered c t.rows

variable {f : Slot} {u t : View} {d e : Directory} {pins ids : List Page}
  {c : Config} {s : Store} {h : Nat} {rs : List Request}

theorem Open.child (a : f.Open c d pins h t) :
    Safe c d (t.root :: pins) h f.v :=
  a.children _ (List.mem_append.mpr (.inr (.head _)))

theorem Open.live (a : f.Open c d pins h t) : Spec.live f.views :=
  fun v m => (a.children v m).rows

theorem Open.lift (a : f.Open c d pins h t) {v : View} {p : Page}
    (m : v ∈ f.views) (mem : p ∈ v.pages) : p ∈ t.pages :=
  childPage a.below m mem

theorem Open.above (a : f.Open c d pins h t) {p : Page}
    (mem : p ∈ f.v.pages) : p ∈ t.pages :=
  a.lift (List.mem_append.mpr (.inr (.head _))) mem

theorem other (m : u ∈ f.l ++ f.r) : u ∈ f.views := by
  cases List.mem_append.mp m with
  | inl left => exact List.mem_append.mpr (.inl left)
  | inr right => exact List.mem_append.mpr (.inr (.tail _ right))

-- No page in a retained subtree is on the descent path. This is
-- stronger than checking that the immediate child numbers differ.
theorem Open.off {cmp : Compare} (a : f.Open c d pins h t)
    (ord : KeyOrder c cmp) (data : Present c s d)
    (mem : u ∈ f.l ++ f.r) {p : Page} (hp : p ∈ u.pages) : p ∉ f.v.pages := by
  intro bad
  let ⟨x, here, there⟩ :=
    (a.children _ (other mem)).image.overlap a.child.image data hp bad
  have asc := a.asc
  rw [a.rows, surround] at asc
  apply lt_irrefl ord x.1
  cases List.mem_append.mp mem with
  | inl m =>
    rw [List.append_assoc] at asc
    exact MapProof.across asc (memberRows m here) (List.mem_append_left _ there)
  | inr m =>
    exact MapProof.across asc (List.mem_append_right _ there) (memberRows m here)

def Kept (f : Slot) (c : Config) (d : Directory) (pins : List Page)
    (h : Nat) := ∀ v, v ∈ f.l ++ f.r → Safe c d pins h v

theorem Open.keep {cmp : Compare} (a : f.Open c d pins h t)
    (ord : KeyOrder c cmp) (data : Present c s d)
    (protect : Protect d rs ids) (inside : ∀ p, p ∈ ids → p ∈ f.v.pages) :
    f.Kept c (final d rs) (t.root :: pins) h := by
  intro v m
  have safe := a.children _ (other m)
  refine safe.move ?_ safe.free
  intro p hp
  let ⟨node, loc⟩ := safe.image.tracked _ hp
  exact SpliceRun.preserved (protect _ _ loc fun bad =>
    a.off ord data m hp (inside p bad))

theorem Open.replace {newPins : List Page} {ps : List Page}
    {js : List Bytes} {xs : List Entry}
    (a : f.Open c d pins h t) (tr : Transitive c) (kept : f.Kept c e newPins h)
    (put : Forest c e newPins h ps js xs) (ok : FitsGap c f.lo f.hi f.v.rows xs) :
    Forest c e newPins h (f.l.map View.root ++ ps ++ f.r.map View.root)
      (f.lo ++ js ++ f.hi) (f.surround xs) := by
  have edit := put.replace (l := f.l) (r := f.r) (vs := [f.v]) (ks := [])
    (lo := f.lo) (hi := f.hi) tr a.part a.live a.left rfl
  rw [Tree.contents_one] at edit
  exact edit ok kept

end Slot

variable {c : Config} {d : Directory} {s : Store} {cmp : Compare}
  {pins : List Page} {h : Nat} {t : View} {p : Page}
  {ps : List Page} {ks : List Bytes} {i : Nat}

theorem focus (a : Safe c d pins h t)
    (ord : KeyOrder c cmp) (base : RemovePath.Inputs c d s)
    (loc : d t.root = some (.branch ps ks)) (index : ps[i]? = some p) :
    ∃ k f, h = k + 1 ∧ Slot.Open f c d pins k t ∧
      f.pages = ps ∧ f.keys = ks ∧ f.lo.length = i ∧ f.v.root = p := by
  obtain ⟨k, vs, rfl, rfl, part, rows, below, sub⟩ := a.image.ofBranch loc
  rw [List.getElem?_map] at index
  cases atI : vs[i]? with
  | none => rw [atI] at index; cases index
  | some v =>
    rw [atI] at index
    have root : v.root = p := Option.some.inj index
    let ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp atI
    have split : vs.take i ++ v :: vs.drop (i + 1) = vs := by
      rw [← eq, ← List.drop_eq_getElem_cons lt, List.take_append_drop]
    have le : i ≤ ks.length := Nat.le_of_lt_succ (show i < ks.length + 1 from
      Nat.lt_of_lt_of_eq lt (arity part))
    let f : Slot := ⟨vs.take i, v, vs.drop (i + 1), ks.take i, ks.drop i⟩
    have views : f.views = vs := split
    have keys : f.keys = ks := List.take_append_drop _ _
    have left : f.lo.length = i := List.length_take_of_le le
    have tree := a.image.tree ord base
    refine ⟨k, f, rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
      (Tree.tree_laws _ _ _ _ tree).2.1 ord.trans⟩, congrArg (List.map View.root) views,
      keys, left, root⟩
    · rw [Slot.pages, views, keys]
      exact loc
    · exact (List.length_take_of_le (Nat.le_of_lt lt)).trans left.symm
    · change (vs.drop _).length = (ks.drop _).length
      rw [List.length_drop, List.length_drop, arity part, Nat.add_sub_add_right]
    · rw [views, keys]; exact part
    · have result := rows.trans (congrArg contents views.symm)
      rw [Slot.views, Tree.contents_append, Tree.contents_cons,
        ← List.append_assoc] at result
      exact result
    · rw [views]; exact below
    · rw [views]
      intro u m
      have img := sub u m
      refine Safe.pin ⟨img, ?_, img.nonempty base.2.2⟩
        (a.image.noBack img base.2.2)
      exact fun _ hp => a.free _ (childPage below m hp)

end TreeEdit
