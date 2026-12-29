-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryReadsSpec
import UpdateProbeSpec

namespace Update.Service
open Spec Dispatch TreeEdit TreeFlow TreeFlow.Grow TreeFlow.Cascade PageLog
open TreeFlow.Rebuild (Grant)
open Direct.Reads

-- A successful service call passes its reply to the suspended
-- frame. The allocator supplies a fresh destination of the requested
-- size. The separator only sees the adjacent runs of keys.
def reserve (fits : Grant → Prop) (next : Grant → Prop) :=
  ∃ g, fits g ∧ next g

def separateAt (c : Config) (pick : Separator) (xs ys : List Entry)
    (next : Bytes → Prop) :=
  ∃ k, Key c k ∧ Boundary pick xs ys k ∧ next k

-- Branches depend only on measurements in the current frame. In
-- particular no caller chooses which repair or split to request.
def test (p yes no : Prop) := (p ∧ yes) ∨ (¬p ∧ no)

def refill (pick : Separator) (d : Directory) (t : Tip) (next : Leaf → Prop) :=
  test (Rebuild.divide t.a.c t.rows)
    (reserve (fun g => g.Fits t.a.c d t.left) fun g =>
      reserve (fun h => h.Fits t.a.c (PageLog.advance d (g.make t.left))
        t.rightRows) fun h =>
      separateAt t.a.c pick t.left t.rightRows fun k => next (.split g h k))
    (reserve (fun g => g.Fits t.a.c d t.rows) fun g => next (.single g))

def outside (pick : Separator) (d : Directory) (t : Tip)
    (next : Grant → Bytes → Prop) :=
  let pair := [(t.a.k, t.a.v)]
  reserve (fun g => LeafCall.Alloc t.a d g.p g.buf) fun g =>
    if t.l.length = 0 then separateAt t.a.c pick pair t.old (next g)
    else separateAt t.a.c pick t.old pair (next g)

def insertLeaf (pick : Separator) (d : Directory) (t : Tip) (next : Leaf → Prop) :=
  test (t.found = false ∧ LeafCall.large t.a)
    (outside pick d t fun g k => next (.large g k))
    (test (t.own = true ∧ t.x.Permission t.a)
      (next .edit)
      (test (t.found = true ∧ t.kv.2.length = t.a.v.length)
        (reserve (fun g => LeafCall.CopyStorage t.a d g.p g.buf)
          fun g => next (.copy g))
        (test (t.found = false ∧ t.x.Append t.a)
          (outside pick d t fun g k => next (.append g k))
          (refill pick d t next))))

def putParent (d : Directory) (l : Lift.Layer) (r : Result) (own : Bool)
    (next : BranchRead → Prop) :=
  match r.sibling with
  | none =>
    test (r.left.1 = l.child ∧ r.left.2.toNat = (l.a.sum l.i).toNat)
      (next .keep)
      (if own then next .patch else
        reserve (fun g => Lift.Copy l d g.p g.buf) fun g => next (.copy g))
  | some (k, y) =>
    let b := Lift.Add.mk l r k y
    test b.split
      (reserve (fun g => Lift.storage l.c d g (Lift.leftKeys b.parts)) fun g =>
        reserve (fun h => Lift.storage l.c (PageLog.advance d (Lift.left b.parts g))
          h (Lift.rightKeys b.parts)) fun h => next (.split k y g h))
      (reserve (fun g => Lift.storage l.c d g b.parts.keys)
        fun g => next (.single k y g))

-- A read supplies the page, not a logical gap, a found key or a
-- position in the directory. Check the slot against the page bytes.
-- The rows are split at that index to name the accessor's ranges.
structure OpenLeaf (cmp : Compare) (d : Directory) (s : Store) (t : Tip) : Prop where
  rows : d t.a.p = some (.leaf t.old)
  read : s t.a.p = some t.a.page
  input : Input t.a.c t.a.k t.a.v
  bounds : BuilderBudget.Pairs t.old
  slot : probe t.a.c cmp t.a.k t.a.page false = some (t.l.length, t.found)
  unused : t.found = false → t.kv = LeafCall.miss

-- Each child invocation finishes before its caller tests the reply.
-- Record the constructor payload source and requests at the leaf
-- separately from the growing prefix of branch writes.
inductive Insertion (cmp : Compare) (pick : Separator) (d : Directory) (s : Store) :
    Up → Tip → List Request → Prop where
  | leaf (t : Tip) (opened : OpenLeaf cmp d s t) {r rs}
      (calls : insertLeaf pick d t fun e => e.apply t = (r, rs)) :
    Insertion cmp pick d s ⟨t.a, t.right, r, rs, [t.a.p]⟩ t rs
  | rise (l : Lift.Layer) (own hit : Bool) {u t base r rs}
      (opened : Parent l d s)
      (slot : probe l.c cmp l.key l.a.page true = some (l.i, hit))
      (child : Insertion cmp pick d s u t base)
      (args : u.a = l.childSource) (right : u.right = l.rightmost)
      (apart : l.p ∉ u.ids)
      (calls : putParent (final d u.rs) l u.r own fun e =>
        e.apply l u.r = (r, rs)) :
    Insertion cmp pick d s
      ⟨l.parent, l.right, r, u.rs ++ rs, l.p :: u.ids⟩ t base

def splitRoot (c : Config) (d : Directory) (u : Up)
    (next : Child → List Request → Prop) :=
  match u.r.sibling with
  | none => next u.r.left []
  | some (k, y) =>
    let b := fork u.r.left k y
    reserve (fun g => Storage c (final d u.rs) g.p g.buf (b.size c))
      fun g => next (g.p, stale) [⟨g.p, b.build g.buf⟩]

end Update.Service
