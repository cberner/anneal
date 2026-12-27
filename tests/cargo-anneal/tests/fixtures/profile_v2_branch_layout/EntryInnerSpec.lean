-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntrySendSpec

namespace Direct.Repair
open Spec Dispatch TreeFlow TreeFlow.Repair TreeFlow.RemovePath
open PageLog PlanDelete BuilderBudget

def get (p : Parent) (data : Bytes) :=
  let q := p.number p.neighbor
  [slot p.a p.neighbor q, Path.load p.c q data]

def branchView (b : Bool) (a : Pair) :=
  get a.p a.page ++ read b a.peer ++ [count a.p.a, count a.p.a]

def callNode (x : Child) :=
  Event.call 39 [nested, num x.1, .word x.2.toNat] unit

def callKey (id : Nat) (k : Bytes) :=
  Event.call id [nested, .bytes k] unit

-- Preserve the separator between the old child and its adjacent
-- sibling. The order of the three pushes depends on which side
-- the sibling occupies.
def push (b : Bool) (a : Pair) (n : Nat) (calls : List Event) :=
  let sep := callKey 33 a.link
  let all := Event.call 146 [nested, a.peer.rd] unit
  let w := width a.p.c.keyWidth
  let header := [count a.peer, .call (Path.fixed b) [] w,
    .call 38 [allocator a.p.c, tracking, .word (a.count + n), w] nested,
    key a.p.a a.p.low a.link]
  header ++ if a.p.i < a.p.neighbor then calls ++ [sep, all]
    else all :: sep :: calls

def singleton (b : Bool) (a : Pair) (x : Child) := push b a 1 [callNode x]

def group (b : Bool) (a : Pair) (v : Parts) :=
  push b a v.nodes.length (v.nodes.map callNode ++ v.keys.map (callKey 34))

def Inside (b : Bool) (a : Pair) (m : Merge) (v : Parts)
    (rows : List Event) (x : Joined) (u : Reply) :=
  Finished b a.p.c (a.p.rebuilt x) u ∧
  Sweep b m u.arg (branchView b a) (rows ++ deliver b m (a.need v) x)

end Direct.Repair
