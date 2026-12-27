-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryReplaySpec
import EntryReadsSpec
import EntryReleaseSpec

namespace Direct
open Spec Dispatch TreeEdit TreeFlow PageLog TreeFlow.Grow TreeFlow.RemovePath
open TreeFlow.Rebuild (Grant)

def topCalls (a : Source) (r : Result) (x : Child) :=
  let last := setRoot x.1 x.2.toNat (r.length a.n)
  match r.sibling with
  | none => (start a r ++ [last], [])
  | some (k, y) =>
    (start a r ++ [Event.call Site.keyWidth [] (width a.c.keyWidth),
      Branch.create a.c 2, pushChild r.left, pushKey Site.pushBorrowed k,
      pushChild y] ++ Branch.build x.1 ++ [last], [writable x.1, .bytes k])

-- Link each recursive call to the replies supplied at that frame.
-- A parent consumes its child's return and appends only its own
-- requests. The result tuple and log are outputs of the derivation.
inductive Pushed (d : Directory) : Reads.Path → Reads.Up → Prop where
  | leaf (t : Cascade.Tip) (e : Reads.Leaf) :
    Pushed d (.leaf t e)
      ⟨t.a, t.right, (e.apply t).1, (e.apply t).2, [t.a.p]⟩
  | step (l : Lift.Layer) (e : Reads.BranchRead) {lower v}
      (child : Pushed d lower v)
      (input : e.Allowed l v.r (final d v.rs)) :
    Pushed d (.branch l e lower)
      ⟨l.parent, l.right, (e.apply l v.r).1, v.rs ++ (e.apply l v.r).2,
        l.p :: v.ids⟩

inductive Pulled (pick : Separator) (j : Job) (d : Directory) (s : Store) :
    Cuts.Path → Cuts.Up → Prop where
  | leaf : Pulled pick j d s .leaf
      ⟨⟨j.reply, j.immediate, [j.a.p]⟩, j.start, []⟩
  | step (w : TreeFlow.Repair.Parent) (e : Cuts.Read) {lower v}
      (child : Pulled pick j d s lower v)
      (input : e.Allowed pick w v.t.p d s (final d v.rs) v.r) :
    Pulled pick j d s (.branch w e lower)
      ⟨⟨(e.apply w v.t.p).r, v.rs ++ (e.apply w v.t.p).rs,
        v.ids ++ (e.apply w v.t.p).ids⟩, above w v.t (e.apply w v.t.p).r,
        v.hs ++ [save w (e.apply w v.t.p).r]⟩

-- Pushed and Pulled describe the model's recursive returns. Check
-- the captured continuations for those returns and pass them to the
-- entry. Applying this projection to full MIR executions requires
-- the recursive calls to refine these relations.
def Insertion (byte : Bool) (b : Instance) (c : Config) (d : Directory)
    (s : Store) (w : Reads.Path) (g : Grant) (n : Nat)
    (u : Reads.Up) (o : Observation) :=
  let a := { u.a with n := n }
  Pushed d w u ∧ Path.Routed c.keyWidth.isNone d s u.a true u.r u.rs u.ids ∧
  Rise.Written c.keyWidth.isNone d s u.a true u.r u.rs u.ids ∧
  o.Ran a.c b (initial a.c (.bytes a.k) (.bytes a.v)
    (present (header a.p a.sum.toNat n))) ∧
  o.Accepts byte (topCalls a u.r (u.install g).1).1 none

def Missing (byte : Bool) (b : Instance) (c : Config) (t : Driver.Search)
    (key : Bytes) (allow : Bool) (old reply : Data) (o : Observation) :=
  Path.Searched c key allow false t reply ∧
  o.Ran c b (Driver.initial c key allow old) ∧
  o.Accepts byte [Driver.loaded c t.p t.image,
    Driver.descend c t.p t.image key allow false reply] none

def hits (c : Config) (j : Job) (key : Bytes) (n : Nat) (u : Cuts.Up) :=
  [Driver.loaded c u.t.p u.t.image,
    Driver.descend c u.t.p u.t.image key j.allow true u.r.arg,
    Driver.finish c u.r.arg (n - 1)]

def Deletion (byte : Bool) (b : Instance) (c : Config) (pick : Separator)
    (d : Directory) (s : Store) (j : Job) (w : Cuts.Path) (g : Grant)
    (key : Bytes) (n sum : Nat) (u : Cuts.Up) (cell : Data) (o : Observation) :=
  let old := present (header u.t.p sum n)
  Pulled pick j d s w u ∧ Path.Searched c key j.allow true u.t u.r.arg ∧
  Repair.Ascend c.keyWidth.isNone j d s u.t u.hs u.r u.rs u.ids ∧
  Replay.Stored c.keyWidth.isNone c (n - 1) u.r g.p old cell ∧
  o.Ran c b (Driver.initial c key j.allow old) ∧
  o.Accepts byte (hits c j key n u) (some cell)

-- The run may choose any returned tuple and any successful
-- observation. Its entire reply (including the page requests),
-- entry trace, return value and final root must be determined.
def Determines {α : Type} (run : α → Observation → Prop) (reply : α)
    (es : List Event) (ds : List Data) (out root : Data) :=
  (∃ u o, run u o) ∧
    ∀ u o, run u o → u = reply ∧ o.Matches es ds out root

def InsertRun (byte : Bool) (b : Instance) (c : Config) (d : Directory)
    (s : Store) (w : Reads.Path) (g : Grant) (n : Nat) :=
  let u := w.up
  let x := (u.install g).1
  let es := topCalls { u.a with n := n } u.r x
  Determines (Insertion byte b c d s w g n) u es.1 es.2
    (success (.fields [u.r.saved, u.r.inserted]))
    (present (header x.1 x.2.toNat (u.r.length n)))

def MissRun (byte : Bool) (b : Instance) (c : Config) (t : Driver.Search)
    (key : Bytes) (allow : Bool) (old : Data) :=
  Determines (Missing byte b c t key allow old) (subtree t.p)
    [Driver.loaded c t.p t.image,
      Driver.descend c t.p t.image key allow false (subtree t.p)]
    [] (success absent) old

def DeleteRun (byte : Bool) (b : Instance) (c : Config) (pick : Separator)
    (d : Directory) (s : Store) (j : Job) (w : Cuts.Path) (g : Grant)
    (key : Bytes) (n sum : Nat) :=
  let u := w.up j
  let cell := endRoot (n - 1) (Cuts.install g u.r).1
  Determines (fun p : Cuts.Up × Data =>
    Deletion byte b c pick d s j w g key n sum p.1 p.2)
    (u, cell) (hits c j key n u) [] (success (Driver.found true)) cell

end Direct
