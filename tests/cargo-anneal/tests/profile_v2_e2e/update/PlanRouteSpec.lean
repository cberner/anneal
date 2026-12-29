-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PlanSpec

namespace Update.Plan
open Spec Dispatch TreeFlow TreeEdit PageLog Machine EditCheck

def idle : Work := ⟨⟨[], [], [], none, [], []⟩, none⟩

noncomputable def spawn (c : Config) (p : Page) (buf k v : Bytes) : Work :=
  let events := Direct.spawn c p k v (Grow.written c buf k v)
  ⟨⟨events, [], [], none, [], [Grow.singleton p buf k v]⟩, none⟩

def missed (c : Config) (k : Bytes) (t : Driver.Search) : Work :=
  let events := [Driver.loaded c t.p t.image,
    Driver.descend c t.p t.image k true false (subtree t.p)]
  ⟨⟨events, [], [], none, [], []⟩, none⟩

-- Use the opened leaf to select the old value. No map lookup or
-- proposed public result occurs in the check.
noncomputable def insert (n : Nat) (w : Direct.Reads.Path)
    (g : Rebuild.Grant) : Work :=
  let u := w.up
  let root := u.install g
  let calls := Direct.topCalls { u.a with n := n }
    (Call.response w (Call.slotValue w)) root.1
  ⟨⟨calls.1, calls.2, [], none, u.rs, root.2⟩, none⟩

def finish (n : Nat) (p : Page) : RemovePath.Reply → RootEdit
  | .tree q => .keep q n
  | .empty => .empty
  | .child x => .promote x n
  | .branch parts => .branch parts p n
  | .leaf j => .leaf j.a.p j.a.page j.a.ids j.single p

-- Derive both the expected finish trace and the writer's input from
-- the child reply. The count here is the number of surviving rows.
noncomputable def removed (fixed : Bool) (c : Config) (k : Bytes) (n : Nat)
    (j : RemovePath.Job) (w : Direct.Cuts.Path) (g : Rebuild.Grant)
    (i : Nat) (v : Bytes) : Work :=
  let u := w.up j
  let root := Direct.Cuts.install g u.r
  let guard := Guard.payload c j.a.p j.a.page i v (Guard.source j)
  let events := [Driver.loaded c u.t.p u.t.image,
    .call Site.descendDelete (Driver.Args c u.t.p u.t.image k true)
      (Guard.reply u.r.arg guard),
    Driver.finish c u.r.arg n]
  let log := Direct.Replay.services (!fixed) c n u.r g.p
  ⟨⟨events, [], log, some (RemovePath.endRoot n root.1), u.rs, root.2⟩,
    some (finish n g.p u.r)⟩

noncomputable def delete (fixed : Bool) (c : Config) (k : Bytes) (n : Nat)
    (j : RemovePath.Job) (w : Direct.Cuts.Path) (g : Rebuild.Grant) :
    Option Work := do
  let [i] := j.a.ids | none
  let (key, v) ← j.xs[i]?
  if key = k then some (removed fixed c k (n - 1) j w g i v) else none

end Update.Plan
