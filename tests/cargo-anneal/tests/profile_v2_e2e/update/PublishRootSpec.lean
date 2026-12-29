-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublishDeleteSpec
import EntryReplaySpec

namespace Update.Publish
open Spec Dispatch TreeFlow TreeFlow.RemovePath PageLog
open TreeFlow.Rebuild (Grant)

-- Interpret the reply delivered to finish_delete. Only a pending
-- group uses the root reservation. Observe the complete service
-- sequence and the cell read by the captured return block.
def services (b : Bool) (c : Config) (n : Nat) (src dst : Page) :
    Data → Option (List Event)
  | .tagged 1 [] => some []
  | .tagged 0 [p] => do
    let q ← number p
    some [Direct.Publish.set q 999 n]
  | .tagged 4 [p, .word sum] => do
    let q ← number p
    some [Direct.Publish.set q sum n]
  | .tagged 2 [.bytes image, sel] => do
    let ids ← positions sel
    let a := Cut.mk c src image ids dst
    some (Direct.Publish.read b a ++ Direct.Publish.leaf b a sel)
  | .tagged 3 [nodes, keys] => do
    let parts ← group (.tagged 3 [nodes, keys])
    some (Direct.Publish.branch b c parts dst n)
  | _ => none

-- Read the output lease from the actual builder response. For
-- a branch the pushes precede the builder. For a leaf the two
-- occupancy queries follow it.
noncomputable def root (xs : List Entry) (buf : Bytes) (es : List Event) :
    Data → Option (List Request)
  | .tagged 1 [] | .tagged 0 [_] | .tagged 4 [_, _] => some []
  | .tagged 2 [_, sel] => do
    let ids ← positions sel
    let some (Event.call 162 [_] (.tagged 0 [page])) := es[10]? | none
    let p ← target page
    some [⟨p, .buildLeaf buf (LeafErase.survivors ids 0 xs)⟩]
  | .tagged 3 [ns, ks] => do
    let parts ← group (.tagged 3 [ns, ks])
    let _ :: _ :: _ :: Event.call 159 [_] (.tagged 0 [page]) :: _ := es.reverse | none
    let p ← target page
    some [Lift.single parts ⟨p, buf⟩]
  | _ => none

def Closed (b : Bool) (c : Config) (n : Nat) (j : Job) (g : Grant)
    (old reply : Data) (es : List Event) (cell : Data) (rs : List Request) :=
  ∃ arg, removed reply = some arg ∧ services b c n j.a.p g.p arg = some es ∧
    Direct.Replay.Ended b (Direct.Replay.tick b 0 (Finish.initial c old arg n)) es cell ∧
    root j.xs g.buf es arg = some rs

end Update.Publish
