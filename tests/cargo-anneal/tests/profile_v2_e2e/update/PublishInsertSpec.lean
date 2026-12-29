-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FrameStackSpec

namespace Update.Publish
open Spec Dispatch TreeFlow TreeFlow.Grow TreeFlow.Cascade PageLog

-- A frame knows its source image and the previous contents of new
-- allocations. Obtain destinations, methods, keys, values and child
-- checksums from the projected execution. No field contains a write,
-- a controller reply or an output page.
inductive Context where
  | leaf (t : Tip) (buffers : List Bytes)
  | branch (l : Lift.Layer) (buffers : List Bytes)

def leafBuffers : Direct.Reads.Leaf → List Bytes
  | .edit | .copy _ => []
  | .large g _ | .append g _ | .single g => [g.buf]
  | .split g h _ => [g.buf, h.buf]

def branchBuffers : Direct.Reads.BranchRead → List Bytes
  | .keep | .patch | .copy _ => []
  | .single _ _ g => [g.buf]
  | .split _ _ g h => [g.buf, h.buf]

-- Read the page and builder buffers from this transaction's
-- input path. No event, output row or write enters this selection.
def context : Direct.Reads.Path → List Context
  | .leaf t e => [.leaf t (leafBuffers e)]
  | .branch l e lower => .branch l (branchBuffers e) :: context lower

def number : Data → Option Page
  | .fields [.word r, .word i, .word o] => some ⟨r, i, o⟩
  | _ => none

def target : Data → Option Page
  | .fields [.token 7, p, .fields []] => number p
  | _ => none

def granted : Frame.Input → Option (Nat × Page)
  | .event (.call id _ (.tagged 0 [x])) => do
      let p ← target x
      some (id, p)
  | _ => none

-- LeafMutator methods 85 and 87 share a receiver. On replacement
-- the key stays in its original slot.
def editAt (t : Tip) (xs : List Frame.Input) : Option (List Request) := do
  let start := if t.found then 5 else 1
  let (171, p) ← xs[start + 1]?.bind granted | none
  match xs[start + 6]? with
  | some (Frame.Input.event (.call 85 [_, _, .bytes k, .bytes v] _)) =>
    some [⟨p, .insert t.l t.r k v⟩]
  | some (Frame.Input.event (.call 87 [_, _, .bytes v] _)) =>
    some [⟨p, .replace t.l t.r t.kv.1 t.kv.2 v⟩]
  | _ => none

def patchAt (t : Tip) (xs : List Frame.Input) : Option (List Request) := do
  let (158, p) ← xs[6]?.bind granted | none
  let some (Frame.Input.event (.copy _ _ _ v)) := xs[11]? | none
  let some (Frame.Input.core .vecPush [_, old] _) := xs[14]? | none
  let q ← number old
  some [⟨p, .patch t.a.p t.l t.r t.kv.1 t.kv.2 v⟩, ⟨q, .retire⟩]

def addAt (i : Nat) (buf : Bytes) (xs : List Frame.Input) : Option (List Request) := do
  let some (Frame.Input.event (.call 70 [_, .bytes k, .bytes v] _)) := xs[i]? | none
  let (162, p) ← xs[i + 1]?.bind granted | none
  some [⟨p, .buildLeaf buf [(k, v)]⟩]

-- Keep pushes in order, followed by the builder result and exactly
-- one retirement. A miss closes the old page, a hit on an owned
-- page frees it after taking the snapshot, and another hit queues it.
inductive Build where
  | push (kv : Entry)
  | one (p : Data)
  | two (p q : Data)
  | retire (p : Data)
  | invalid

def observe : Frame.Input → Option Build
  | .event (.call 70 [.fields [.token 8, .fields []], .bytes k, .bytes v]
      (.fields [])) => some (.push (k, v))
  | .event (.call 162 [.fields [.token 8, .fields []]] (.tagged 0 [p])) =>
    some (.one p)
  | .event (.call 161 [.fields [.token 8, .fields []]]
      (.tagged 0 [.fields [p, .bytes _, q]])) => some (.two p q)
  | .event (.call 169 [_, p] (.fields []))
  | .event (.call 166 [_, p, _] (.fields []))
  | .core .vecPush [.token 5, p] (.fields []) => some (.retire p)
  | .event (.call 70 _ _) | .event (.call 162 _ _) | .event (.call 161 _ _)
  | .event (.call 169 _ _) | .event (.call 166 _ _) | .core .vecPush _ _ =>
    some .invalid
  | _ => none

def pushed : List Build → List Entry × List Build
  | .push kv :: rest =>
    let (xs, tail) := pushed rest
    (kv :: xs, tail)
  | tail => ([], tail)

-- Both the split point and the rows of each page depend on the
-- builder arguments. No rows or retirement are taken from the tip.
noncomputable def builtAt (buffers : List Bytes) (xs : List Frame.Input) :
    Option (List Request) :=
  let (rows, tail) := pushed (xs.filterMap observe)
  match buffers, tail with
  | [a], [.one u, .retire old] => do
    let p ← target u
    let r ← number old
    some [⟨p, .buildLeaf a rows⟩, ⟨r, .retire⟩]
  | [a, b], [.two u v, .retire old] => do
    let p ← target u
    let q ← target v
    let r ← number old
    let i := Rebuild.cut rows
    some [⟨p, .buildLeaf a (rows.take i)⟩,
      ⟨q, .buildLeaf b (rows.drop i)⟩, ⟨r, .retire⟩]
  | _, _ => none

noncomputable def leafWrites (t : Tip) (buffers : List Bytes)
    (x : Frame.Start) : Option (List Request) :=
  match x.pc, buffers with
  | 54, [] => editAt t x.inputs
  | 89, [] => patchAt t x.inputs
  | 14, [a] => addAt 4 a x.inputs
  | 142, [a] => addAt 7 a x.inputs
  | 168, bs => builtAt bs x.inputs
  | _, _ => none

def sibling : Data → Option (Option (Bytes × Child))
  | .tagged 0 [] => some none
  | .tagged 1 [.fields [.bytes k, p, .word sum]] => do
    let q ← number p
    some (some (k, q, BitVec.ofNat 128 sum))
  | _ => none

def decode : Data → Option Result
  | .tagged 0 [.fields [p, .word sum, extra, inserted, old]] => do
    let left ← number p
    let rest ← sibling extra
    let saved ← match old with
      | .tagged 0 [] => some none
      | .tagged 1 [g] => some (some g)
      | _ => none
    some ⟨(left, BitVec.ofNat 128 sum), rest, inserted, saved⟩
  | _ => none

-- Read the parent operation from write_child_page, together with
-- the target lease and the release in the copy-on-write case.
def changeAt (l : Lift.Layer) (xs : List Frame.Input) : Option (List Request) := do
  let (op, dst) ← (xs[4]?.bind granted).orElse fun _ => xs[5]?.bind granted
  let i := if op = 171 then 7 else 11
  let some (Frame.Input.event (.call 155 [_, .word atSlot, child, .word sum] _)) := xs[i]? | none
  let q ← number child
  let set := Request.mk dst (.redirect l.a.ps l.a.ks atSlot q (BitVec.ofNat 128 sum))
  if op = 171 then some [set]
  else if op = 158 then
    let some (Frame.Input.event (.call 169 [_, old] _)) := xs[14]? | none
    let p ← number old
    some [⟨dst, .copyBranch l.p l.a.ps l.a.ks⟩, set, ⟨p, .retire⟩]
  else none

-- A parent bypasses the builder only on a keep or a child patch.
-- On a rebuild decode the child numbers and their checksums together,
-- preserving the order of both the node and separator arrays.
inductive Part where
  | node (x : Child)
  | key (k : Bytes)
  | result (e : Build)

def branchCall : Frame.Input → Option Part
  | .event (.call 39 [.fields [.token 9, .fields []],
      .fields [.word r, .word i, .word o], .word sum] (.fields [])) =>
    some (.node (⟨r, i, o⟩, BitVec.ofNat 128 sum))
  | .event (.call 33 [.fields [.token 9, .fields []], .bytes k] (.fields []))
  | .event (.call 34 [.fields [.token 9, .fields []], .bytes k] (.fields [])) =>
    some (.key k)
  | .event (.call 159 [.fields [.token 9, .fields []]] (.tagged 0 [p])) =>
    some (.result (.one p))
  | .event (.call 160 [.fields [.token 9, .fields []]]
      (.tagged 0 [.fields [p, .bytes _, q]])) => some (.result (.two p q))
  | .event (.call 169 [_, p] (.fields [])) => some (.result (.retire p))
  | .event (.call 39 _ _) | .event (.call 33 _ _) | .event (.call 34 _ _)
  | .event (.call 159 _ _) | .event (.call 160 _ _) | .event (.call 169 _ _) =>
    some (.result .invalid)
  | _ => none

def assembled : List Part → Parts × List Part
  | .node x :: xs =>
    let (p, rest) := assembled xs
    (⟨x :: p.nodes, p.keys⟩, rest)
  | .key k :: xs =>
    let (p, rest) := assembled xs
    (⟨p.nodes, k :: p.keys⟩, rest)
  | xs => (⟨[], []⟩, xs)

noncomputable def builtBranch (bs : List Bytes) (inputs : List Frame.Input) :
    Option (List Request) :=
  let (parts, tail) := assembled (inputs.filterMap branchCall)
  match bs, tail with
  | [a], [.result (.one u), .result (.retire old)] => do
    let p ← target u
    let r ← number old
    some [Lift.single parts ⟨p, a⟩, ⟨r, .retire⟩]
  | [a, b], [.result (.two u v), .result (.retire old)] => do
    let p ← target u
    let q ← target v
    let r ← number old
    some [Lift.left parts ⟨p, a⟩, Lift.right parts ⟨q, b⟩, ⟨r, .retire⟩]
  | _, _ => none

noncomputable def branchWrites (l : Lift.Layer) (buffers : List Bytes)
    (x : Frame.Start) (child : Data) : Option (List Request) :=
  match x.pc, buffers with
  | 317, [] => some []
  | 324, [] => changeAt l x.inputs
  | 362, bs => do
    let r ← decode child
    let some _ := r.sibling | none
    builtBranch bs x.inputs
  | _, _ => none

-- Executes binds each frame's inputs to its actual primitive calls.
-- Reconstruct the child's effects first, then the resumed caller's.
noncomputable def writes : List Context → List Frame.Code → List Data →
    Option (List Request)
  | [.leaf t bs], [p], [_] => leafWrites t bs p.start
  | .branch l bs :: ctx, p :: ps, _ :: ys => do
    let child ← ys.head?
    let lower ← writes ctx ps ys
    let upper ← branchWrites l bs p.start child
    some (lower ++ upper)
  | _, _, _ => none

end Update.Publish
