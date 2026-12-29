-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublishChargeSpec

namespace Update.Publish
open Spec Dispatch TreeFlow TreeFlow.Repair TreeFlow.RemovePath PageLog
open Direct.Path

-- Decode the result of the single-key helper. An owned leaf
-- returned as a subtree has a deferred erase. No publication of
-- that erase is allowed here. The guard still owns the lease.
def cutAt (j : Job) : Data → Option (List Request)
  | .tagged 0 [.fields [.tagged 0 [q], _, _]] => do
    let dst ← number q
    if j.own then some []
    else
      let build := Request.mk dst (.buildLeaf j.buffer (j.a.survivorsOf j.xs))
      some [build, ⟨j.a.p, .retire⟩]
  | .tagged 0 [.fields [.tagged 1 [], _, _]]
  | .tagged 0 [.fields [.tagged 2 [_, _], _, _]] =>
    some [⟨j.a.p, .retire⟩]
  | _ => none

-- At a branch, retain the page and service inputs and discard
-- the saved repair result. The projection below reads only the
-- child address and image from the search record.
inductive Route where
  | tip (j : Job)
  | branch (w : Parent) (service : RepairCall) (below : Route)

-- Project the services, erasing child replies and search results.
def Route.issued (j : Job) : Direct.Cuts.Path → Route
  | .leaf => .tip j
  | .branch w op lower => .branch w (repairCall op) (issued j lower)

def Route.search : Route → Driver.Search
  | .tip j => j.start
  | .branch w _ child =>
    .frame w.parent w.a.page w.a.ps w.a.ks w.i child.search unit

-- A frame can consume exactly one repair. Feed the result derived
-- from the child's return to the branch, then feed that branch's
-- own return to delete_helper. The chronological list of operations
-- is an output of this derivation, as are all three return values.
def replay (step : Parent → Page → RepairCall → Data → Data → List Request → Prop)
    (b : Bool) (c : Config) (k : Bytes) (g : Data) :
    Route → List Data → List Request → Prop
  | .tip j, values, rs =>
    Frame.forwarded b true c k g j.start values ∧
      values[2]?.bind (cutAt j) = some rs
  | .branch w op child, x :: y :: ys, rs =>
    ∃ lower, replay step b c k g child ys lower ∧
      ∃ answer changes, step w child.search.p op (ys.head?.getD unit)
          answer changes ∧
        Frame.Executes ⟨eraseBranch b, Frame.atBranch b true w.a w.i child.search
          k (ys.head?.getD unit) answer⟩ y ∧
        Frame.Executes ⟨deletion b, Frame.pass b false c w.parent w.a.page k y⟩ x ∧
        rs = lower ++ changes
  | _, _, _ => False

-- The execution criterion uses only the observed charges. Equivalence
-- to the functional computation is a separate consequence.
def charged (b : Bool) := replay (Trail.Charged b) b

def reconstructed (b : Bool) :=
  replay (fun w p op input reply changes =>
    apply w p op input = some (reply, changes)) b

-- Preserve every branch input and the exact leaf job issued by the
-- primitive feed. The reply at a branch is derived during execution.
def Route.Follows (c : Config) (j : Job) : Route → Driver.Search → Prop
  | .tip leaf, t => leaf = j ∧ t = j.start ∧ j.a.c = c
  | .branch w _ child, t =>
    w.c = c ∧ ∃ lower after,
      t = .frame w.parent w.a.page w.a.ps w.a.ks w.i lower after ∧
      Follows c j child lower

-- A route has only input pages and local grants. It carries no
-- computed search results, page requests or recursive returns.
structure Accounts (b : Bool) (c : Config) (k : Bytes) (g : Data)
    (t : Driver.Search) (rs : List Request) (j : Job) (path : Direct.Cuts.Path)
    (p : Route) : Prop where
  issued : p = Route.issued j path
  page : p.search.p = t.p
  image : p.search.image = t.image
  follows : p.Follows c j t
  charges : ∀ ps, Frame.CutCalls b true c k g t ps →
    ∀ ys log, (charged b c k g p ys log ↔
      Frame.forwarded b true c k g t ys ∧ log = rs) ∧
        (charged b c k g p ys log → reconstructed b c k g p ys log)

end Update.Publish
