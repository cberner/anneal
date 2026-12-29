-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryBatchSpec
import InsertTreeSpec

namespace Direct.AtLeaf
open Spec Dispatch TreeFlow PageLog TreeFlow.Grow TreeFlow.Cascade
open Rebuild (Grant)

def Refilled (b : Bool) (t : Tip) :=
  Allowed b t.a t.x 89 ∧ Proceed b t.a t.x t.kv ∧
    Edge b t.a t.x 168 ∧ Filled b t.a t.x t.l t.r

-- Index every case by the exact page requests and return tuple.
-- The cases start at the two possible leaf cursors in Path.Leaf.
inductive EditsWith (prior : Data) (b : Bool) (t : Tip) (s : Store) :
    Result → List Request → Prop where
  | fast (ordinary : t.ordinary) (permit : Allowed b t.a t.x 54)
      (out : Bytes) (written : effect t.a.c s t.a.p t.edit = some (some out))
      (ran : Fast prior b t.a t.x t.kv out) :
    EditsWith prior b t s (Rebuild.result t.x t.a.p none) [⟨t.a.p, t.edit⟩]
  | copy (hit : t.found = true) (permit : Allowed b t.a t.x 89) (g : Grant)
      (ran : Copy prior b t.a t.x t.kv g.p g.buf) :
    EditsWith prior b t s (Rebuild.result t.x g.p none) [t.patch g.p, t.oldRetired]
  | large (miss : t.found = false) (early : LeafCall.large t.a)
      (g : Grant) (k : Bytes) (kv : Entry) (only : t.old = [kv])
      (ran : Large b t.a t.x kv g.p (written t.a.c g.buf t.a.k t.a.v) k) :
    EditsWith prior b t s (LeafCall.double t.a g.p k (decide (t.l.length = 0)))
      [singleton g.p g.buf t.a.k t.a.v]
  | append (miss : t.found = false) (ordinary : t.ordinary)
      (permit : Allowed b t.a t.x 89) (next : Proceed b t.a t.x t.kv)
      (edge : Edge b t.a t.x 142)
      (g : Grant) (k : Bytes) (kv : Entry) (last : t.old.getLast? = some kv)
      (ran : Append b t.a t.x kv g.p (written t.a.c g.buf t.a.k t.a.v) k) :
    EditsWith prior b t s (LeafCall.double t.a g.p k false)
      [singleton g.p g.buf t.a.k t.a.v]
  | single (ordinary : t.ordinary) (filled : Refilled b t) (g : Grant)
      (build : Whole b t.a t.x t.rows g.p)
      (ran : Single prior b t.a t.x g.p (g.image t.a.c t.rows)) :
    EditsWith prior b t s (Rebuild.result t.x g.p none) [g.make t.rows, t.oldRetired]
  | both (ordinary : t.ordinary) (filled : Refilled b t) (g h : Grant) (k : Bytes)
      (build : Halves b t.a t.x t.rows g.p h.p k)
      (ran : Double prior b t.a t.x g.p h.p k (g.image t.a.c t.left)
        (h.image t.a.c t.rightRows)) :
    EditsWith prior b t s (Rebuild.result t.x g.p (some (k, h.p, stale)))
      [g.make t.left, h.make t.rightRows, t.oldRetired]

-- The physical plan indexes the previous value with a marker.
-- At the public boundary EditsWith instantiates the same controller
-- with the actual five-field constructor reply instead.
def Edits := EditsWith (guard 11)

end Direct.AtLeaf

namespace Direct.Rise
open Spec Dispatch TreeFlow PageLog TreeFlow.Grow TreeFlow.Cascade
open Rebuild (Grant)

inductive Rebuilt (b : Bool) (x : Lift.Add) : Result → List Request → Prop where
  | single (g : Grant) (ran : Splice.Built b x g.p) :
    Rebuilt b x (Lift.forward x.r (g.p, stale) none)
      [Lift.single x.parts g, retire x.l]
  | split (g h : Grant) (ran : Splice.Split b x g.p h.p) :
    Rebuilt b x (Lift.forward x.r (g.p, stale) (some (middle x, h.p, stale)))
      [Lift.left x.parts g, Lift.right x.parts h, retire x.l]

inductive Joined (b : Bool) (l : Lift.Layer) (r : Result) :
    Result → List Request → Prop where
  | keep (empty : r.sibling = none) (unchanged : l.Same r) (ran : same b l r) :
    Joined b l r (Lift.forward r l.root none) []
  | patch (empty : r.sibling = none) (dirty : ¬l.Same r) (ran : installed b l r) :
    Joined b l r (Lift.forward r (l.p, stale) none) [⟨l.p, Lift.edit l r⟩]
  | clone (empty : r.sibling = none) (dirty : ¬l.Same r)
      (g : Grant) (ran : copied b l r g) :
    Joined b l r (Lift.forward r (g.p, stale) none) (Lift.copiedSteps l r g.p)
  | rebuild (k : Bytes) (y : Child) (extra : r.sibling = some (k, y))
      (sent : (Lift.Add.mk l r k y).sibling = r)
      (packed : Splice.Prepared b ⟨l, r, k, y⟩)
      {u ts} (ran : Rebuilt b ⟨l, r, k, y⟩ u ts) :
    Joined b l r u ts

-- Couple each recursive result to the continuation in the production
-- body. The child writes precede the parent writes at every level.
inductive Written (b : Bool) (d : Directory) (s : Store) :
    Source → Bool → Result → List Request → List Page → Prop where
  | tip (t : Tip) {r rs} (opened : t.Open d s) (choice : t.Choice d r rs)
      (path : Path.Leaf b t.a t.x.i t.found t.right) (ran : AtLeaf.Edits b t s r rs) :
    Written b d s t.a t.right r rs [t.a.p]
  | step (l : Lift.Layer) {r rs ids u ts}
      (opened : Parent l d s)
      (lower : Written b d s l.childSource l.rightmost r rs ids)
      (outside : l.p ∉ ids) (choice : Return l r (final d rs) u ts)
      (path : Path.BranchPath b l r) (ran : Joined b l r u ts) :
    Written b d s l.parent l.right u (rs ++ ts) (l.p :: ids)

end Direct.Rise
