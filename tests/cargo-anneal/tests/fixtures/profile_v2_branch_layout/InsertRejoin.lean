-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import InsertSlots
import CascadeProofs

namespace TreeEdit
open Spec PageLog TreeFlow TreeFlow.Grow TreeFlow.Cascade

variable {c : Config} {d e : Directory} {t : View}
  {pins : List Page} {p q : Page} {h : Nat} {xs : List Entry}
  {ps : List Page} {ks : List Bytes} {out : Option Node}

theorem At.unpin (a : At c d (p :: pins) h q xs) :
    At c (put d p out) pins h q xs :=
  a.single.unpin.only

theorem Forest.forget (a : Forest c d (p :: pins) h ps ks xs) :
    Forest c d pins h ps ks xs := by
  let ⟨vs, roots, part, rows, children⟩ := a
  refine ⟨vs, roots, part, rows, ?_⟩
  intro v m
  have safe := children v m
  exact ⟨safe.image, fun q mem bad => safe.free q mem (.tail _ bad), safe.rows⟩

theorem Forest.overwrite (a : Forest c d (p :: pins) h ps ks xs)
    (off : p ∉ pins) :
    At c (put d p (some (.branch ps ks))) pins (h + 1) p xs :=
  a.unpin.branch (here _ _ _) off

variable {l : Lift.Layer} {r u : Result} {ts : List Request}
  {f : Slot} {b : Lift.Add}

theorem refit (tr : Transitive b.l.c) (hold : Reserved d (b.l.p :: pins))
    (input : Forest b.l.c d (b.l.p :: pins) h b.parts.pages b.parts.keys xs)
    (action : Refit b d u ts) :
    u.old = b.r.old ∧
    Forest b.l.c (final d ts) pins (h + 1) (returns u) (promoted u) xs := by
  cases action with
  | single _ g space =>
    exact ⟨rfl, (input.allocate hold space.1.1).single.unpin⟩
  | split big g j left right =>
    exact ⟨rfl, (input.split (b := b.parts) (g := g) (j := j)
      tr hold big.1 left.1.1 right.1.1).unpin⟩

-- The parent may be unchanged, patched in place, or copied before
-- patching. In all three cases the child array is a single-slot update.
theorem ascend (a : f.Open l.c d pins h t) (tr : Transitive l.c)
    (index : f.lo.length = l.i) (pages : f.pages = l.a.ps)
    (keys : f.keys = l.a.ks) (child : f.v.root = l.child)
    (old : e l.p = some (.branch l.a.ps l.a.ks))
    (hold : Reserved e (l.p :: pins)) (off : l.p ∉ pins)
    (other : f.Kept l.c e (l.p :: pins) h)
    (forest : Forest l.c e (l.p :: pins) h (returns r) (promoted r) xs)
    (fit : FitsGap l.c f.lo f.hi f.v.rows xs) (act : Return l r e u ts) :
    u.old = r.old ∧
    Forest l.c (final e ts) pins (h + 1) (returns u) (promoted u)
      (f.surround xs) := by
  have plain (no : r.sibling = none) :
      Forest l.c e (l.p :: pins) h (l.a.ps.set l.i r.left.1) l.a.ks
        (f.surround xs) := by
    rw [returns, no] at forest
    rw [← pages, ← keys, ← index]
    exact a.redirect tr other forest.only fit
  cases act with
  | same no eq =>
    have input := plain no
    rw [eq.1, ← child, ← pages, ← index, a.unchanged, pages] at input
    exact ⟨rfl, (input.forget.branch old off).single⟩
  | inplace no _ => exact ⟨rfl, ((plain no).overwrite off).single⟩
  | clone no _ g space =>
    let prev := some (Node.branch l.a.ps l.a.ks)
    have pinned : Forest l.c (put e g.p prev) (g.p :: l.p :: pins) h
        (l.a.ps.set l.i r.left.1) l.a.ks (f.surround xs) := by
      let ⟨vs, roots, part, rows, sub⟩ := plain no
      refine ⟨vs, roots, part, rows, ?_⟩
      intro v m
      have safe := sub v m
      exact (safe.fresh space.1.1).pin fun mem =>
        (safe.image.tracked _ mem).ne space.1.1 rfl
    exact ⟨rfl, ((pinned.overwrite (hold.fresh space.1.1)).unpin).single⟩
  | rebuild k y yes action =>
    let add : Lift.Add := ⟨l, r, k, y⟩
    let ⟨ps, ks⟩ := a.pushesAt add pages keys index
    have input : Forest l.c e (l.p :: pins) h add.parts.pages add.parts.keys
        (f.surround xs) := by
      rw [ps, ks]
      rw [returns, promoted, yes] at forest
      exact a.replace tr other forest fit
    exact refit (b := add) tr hold input action

end TreeEdit
