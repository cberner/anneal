-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryResponseSpec

namespace Direct.Reads
open Spec Dispatch TreeFlow PageLog TreeEdit TreeFlow.Grow TreeFlow.Cascade
open TreeFlow.Rebuild (Grant)

-- Local replies have no controller return tuple, page log, root
-- installation or output state. A reservation gives the destination
-- page and its previous bytes. Splits also obtain a separator.
inductive Leaf where
  | edit
  | copy (g : Grant)
  | large (g : Grant) (k : Bytes)
  | append (g : Grant) (k : Bytes)
  | single (g : Grant)
  | split (g h : Grant) (k : Bytes)

def Edge (pick : Separator) (t : Tip) (k : Bytes) :=
  let item := [(t.a.k, t.a.v)]
  if t.l.length = 0 then Boundary pick item t.old k
  else Boundary pick t.old item k

-- These tests are on the incoming page, search and builder inputs.
-- Require the allocation contract only for a grant actually used.
def Leaf.Allowed (t : Tip) (pick : Separator)
    (d : Directory) : Leaf → Prop
  | .edit => t.ordinary ∧ t.x.CanEdit t.a
  | .copy g =>
    t.found = true ∧ ¬t.x.CanEdit t.a ∧ t.kv.2.length = t.a.v.length ∧
      LeafCall.CopyStorage t.a d g.p g.buf
  | .large g k =>
    t.found = false ∧ LeafCall.large t.a ∧ LeafCall.Alloc t.a d g.p g.buf ∧
      Key t.a.c k ∧ Edge pick t k
  | .append g k =>
    t.found = false ∧ t.ordinary ∧ ¬t.x.CanEdit t.a ∧ t.x.Append t.a ∧
      LeafCall.Alloc t.a d g.p g.buf ∧ Key t.a.c k ∧ Edge pick t k
  | .single g =>
    t.rebuild ∧ ¬Rebuild.divide t.a.c t.rows ∧ g.Fits t.a.c d t.rows
  | .split g h k =>
    t.rebuild ∧ Rebuild.divide t.a.c t.rows ∧ g.Fits t.a.c d t.left ∧
      h.Fits t.a.c (PageLog.advance d (g.make t.left)) t.rightRows ∧
      Key t.a.c k ∧ Boundary pick t.left t.rightRows k

noncomputable def Leaf.apply (t : Tip) : Leaf → Result × List Request
  | .edit => (Rebuild.result t.x t.a.p none, [⟨t.a.p, t.edit⟩])
  | .copy g => (Rebuild.result t.x g.p none, [t.patch g.p, t.oldRetired])
  | .large g k =>
    (LeafCall.double t.a g.p k (decide (t.l.length = 0)),
      [singleton g.p g.buf t.a.k t.a.v])
  | .append g k =>
    (LeafCall.double t.a g.p k false, [singleton g.p g.buf t.a.k t.a.v])
  | .single g => (Rebuild.result t.x g.p none, [g.make t.rows, t.oldRetired])
  | .split g h k =>
    (Rebuild.result t.x g.p (some (k, h.p, stale)),
      [g.make t.left, h.make t.rightRows, t.oldRetired])

-- A branch either handles the single returned child, or feeds both
-- children and a separator to its builder. No caller supplies a
-- parent result, the middle key or the root to install.
inductive BranchRead where
  | keep
  | patch
  | copy (g : Grant)
  | single (k : Bytes) (y : Child) (g : Grant)
  | split (k : Bytes) (y : Child) (g h : Grant)

def BranchRead.Allowed (l : Lift.Layer) (r : Result)
    (d : Directory) : BranchRead → Prop
  | .keep => r.sibling = none ∧ l.Same r
  | .patch => r.sibling = none ∧ ¬l.Same r
  | .copy g => r.sibling = none ∧ ¬l.Same r ∧ Lift.Copy l d g.p g.buf
  | .single k y g =>
    let b := Lift.Add.mk l r k y
    r.sibling = some (k, y) ∧ ¬b.split ∧ Lift.storage l.c d g b.parts.keys
  | .split k y g h =>
    let b := Lift.Add.mk l r k y
    r.sibling = some (k, y) ∧ b.split ∧
      Lift.storage l.c d g (Lift.leftKeys b.parts) ∧
      Lift.storage l.c (PageLog.advance d (Lift.left b.parts g)) h
        (Lift.rightKeys b.parts)

noncomputable def BranchRead.apply (l : Lift.Layer) (r : Result) :
    BranchRead → Result × List Request
  | .keep => (Lift.forward r l.root none, [])
  | .patch => (Lift.forward r (l.p, stale) none, [⟨l.p, Lift.edit l r⟩])
  | .copy g => (Lift.forward r (g.p, stale) none, Lift.copiedSteps l r g.p)
  | .single k y g =>
    (Lift.forward r (g.p, stale) none,
      [Lift.single (Lift.Add.mk l r k y).parts g, retire l])
  | .split k y g h =>
    let b := Lift.Add.mk l r k y
    (Lift.forward r (g.p, stale) (some (middle b, h.p, stale)),
      [Lift.left b.parts g, Lift.right b.parts h, retire l])

structure Up where
  a : Source
  right : Bool
  r : Result
  rs : List Request
  ids : List Page

inductive Path where
  | leaf (t : Tip) (e : Leaf)
  | branch (l : Lift.Layer) (e : BranchRead) (lower : Path)

noncomputable def Path.up : Path → Up
  | .leaf t e => ⟨t.a, t.right, (e.apply t).1, (e.apply t).2, [t.a.p]⟩
  | .branch l e lower =>
    let child := lower.up
    let next := e.apply l child.r
    ⟨l.parent, l.right, next.1, child.rs ++ next.2, l.p :: child.ids⟩

def Path.tip : Path → Tip
  | .leaf t _ => t
  | .branch _ _ lower => lower.tip

noncomputable def Path.base : Path → Result × List Request
  | .leaf t e => e.apply t
  | .branch _ _ lower => lower.base

def Path.Allowed (pick : Separator) (d : Directory) (s : Store) : Path → Prop
  | .leaf t e =>
    t.Open d s ∧ (t.found = true → t.kv.1 = t.a.k) ∧ e.Allowed t pick d
  | .branch l e lower =>
    Parent l d s ∧ (∃ hit, Spec.Located l.c l.a.ks l.key l.i hit) ∧
    lower.Allowed pick d s ∧ lower.up.a = l.childSource ∧
    lower.up.right = l.rightmost ∧ l.p ∉ lower.up.ids ∧
    e.Allowed l lower.up.r (final d lower.up.rs)

def Up.Space (c : Config) (g : Grant) (d : Directory) (u : Up) :=
  ∀ k y, u.r.sibling = some (k, y) →
    Storage c (final d u.rs) g.p g.buf ((fork u.r.left k y).size c)

noncomputable def Up.install (g : Grant) (u : Up) : Child × List Request :=
  match u.r.sibling with
  | none => (u.r.left, [])
  | some (k, y) => ((g.p, stale), [⟨g.p, (fork u.r.left k y).build g.buf⟩])

end Direct.Reads
