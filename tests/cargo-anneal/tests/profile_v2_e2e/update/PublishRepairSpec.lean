-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublishInsertSpec
import FrameDeleteSpec
import EntryAscendSpec
import EntryCutsSpec

namespace Update.Publish
open Spec Dispatch TreeFlow TreeFlow.Repair TreeFlow.RemovePath PageLog
open TreeFlow.Rebuild (Grant)

-- Decode the value inside the recursive Result. No implicit zero or
-- default page can stand in for an absent child or malformed argument.
def removed : Data → Option Data
  | .tagged 0 [.fields [answer, _]] => some answer
  | _ => none

def items {α : Type} (f : Data → Option α) : List Data → Option (List α)
  | [] => some []
  | x :: xs => do
    let y ← f x
    let ys ← items f xs
    some (y :: ys)

def node : Data → Option Child
  | .fields [p, .word n] => do
    let q ← number p
    some (q, BitVec.ofNat 128 n)
  | _ => none

def key : Data → Option Bytes
  | .bytes k => some k
  | _ => none

def index : Data → Option Nat
  | .word i => some i
  | _ => none

def positions : Data → Option (List Nat)
  | .tagged 0 [.word i] => some [i]
  | .tagged 1 [.vector xs] => items index xs
  | _ => none

def group : Data → Option Parts
  | .tagged 4 [p, .word sum] => do
    let q ← number p
    some (Pair.root (q, BitVec.ofNat 128 sum))
  | .tagged 3 [.vector xs, .vector ys] => do
    let nodes ← items node xs
    let keys ← items key ys
    some ⟨nodes, keys⟩
  | _ => none

-- The responses at to_single_child, required_bytes and build determine
-- which primitive service is reached. A promotion returns the child
-- of the actual builder, never an independently supplied child.
inductive End where
  | promote
  | short
  | build (g : Grant)

abbrev ResultAtCall := Data × List Request

noncomputable def finish (b : Parts) : End → Option ResultAtCall
  | .promote => do
    let [x] := b.nodes | none
    some (collapse x.1 x.2.toNat, [])
  | .short => some (b.result, [])
  | .build g => some (subtree g.p, [Lift.single b g])

-- Arguments local to one call of apply_child_deletion_result.
-- No constructor stores the child's output, a repair result or
-- the requested writes. Inner and near have the sibling page read
-- by this frame. The child supplies the other half of the group.
inductive RepairCall where
  | replace (own : Bool) (dst : Grant)
  | empty (last : End)
  | inner (page : Bytes) (ps : List Page) (ks : List Bytes)
      (build : Direct.Cuts.Buffers) (last : End)
  | spare (xs : List Entry) (page : Bytes) (single : Bool)
      (dst : Grant) (last : End)
  | merge (xs ys : List Entry) (page : Bytes) (single : Bool) (q : Page)
      (build : Direct.Cuts.Buffers) (sep : Bytes) (last : End)

-- Keep the grants from the primitive path. In particular a choice
-- of physical buffers is observable even when two buffers would
-- produce the same published page.
def lastCall : Direct.Cuts.Size → End
  | .child _ => .promote
  | .short => .short
  | .full g => .build g

def repairCall : Direct.Cuts.Read → RepairCall
  | .redirect _ own g => .replace own g
  | .drop f => .empty (lastCall f)
  | .inner page ps ks _ gs f => .inner page ps ks gs (lastCall f)
  | .spare j page _ buf f => .spare j.xs page j.single ⟨j.a.q, buf⟩ (lastCall f)
  | .merge j page ys gs k f =>
    .merge j.xs ys page j.single j.a.q gs k (lastCall f)

def release (w : Parent) (both : Bool) :=
  if both then [Request.mk (peer w) .retire, ⟨w.parent, .retire⟩]
  else [Request.mk w.parent .retire]

noncomputable def rebuilt (w : Parent) (b : Parts) (last : End)
    (before : List Request) (both : Bool) : Option ResultAtCall := do
  let (answer, tail) ← finish b last
  some (answer, before ++ (tail ++ release w both))

noncomputable def joined (w : Parent) (last : End)
    (made : Joined × List Request) :=
  rebuilt w (w.rebuilt made.1) last made.2 true

-- Resolve the repair at call 189 from the result delivered by
-- call 191. The caller receives the actual response of this step.
noncomputable def apply (w : Parent) (p : Page) (op : RepairCall)
    (response : Data) : Option ResultAtCall := do
  let value ← removed response
  match op, value with
  | .replace own g, .tagged 0 [child] => do
    let q ← number child
    let a := patch w p q g
    let extra := if a.copied own then [Request.mk w.parent .retire] else []
    some (subtree (a.returned own), a.requests own g.buf ++ extra)
  | .empty last, .tagged 1 [] => rebuilt w w.without last [] false
  | .inner page ps ks build last, data => do
    let xs ← group data
    let b := (Pair.mk w page ps ks).join xs
    joined w last (build.branch b)
  | .spare xs page single g last, .tagged 2 [.bytes image, selector] => do
    let ids ← positions selector
    let l := Leaves.mk w image page ids single g.p
    rebuilt w l.exchanged last [⟨g.p, .buildLeaf g.buf (l.cut.survivorsOf xs)⟩] false
  | .merge xs ys page single q build sep last, .tagged 2 [.bytes image, selector] => do
    let ids ← positions selector
    let l := Leaves.mk w image page ids single q
    joined w last (build.leaf (together l xs ys) sep)
  | _, _ => none

end Update.Publish
