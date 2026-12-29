-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublishTrailSpec

namespace Update.Publish.Trail
open Spec Dispatch TreeFlow TreeFlow.Repair TreeFlow.RemovePath PageLog

-- The bulk push at 124 supplies both the old image and the selection.
-- Reject a read from another image even if the selector is identical.
def surviving (page : Bytes) (xs : List Entry) : Event → Option (List Entry)
  | .call 124 [_, .fields [.page old, _, _, _], sel] (.fields []) => do
    if old = page then
      let ids ← positions sel
      some (LeafErase.survivors ids 0 xs)
    else none
  | _ => none

def sibling (page : Bytes) : Event → Bool
  | .call 73 [_, .fields [.page old, _, _, _], .tagged 0 []] (.fields []) =>
    decide (old = page)
  | _ => false

-- Preserve the order of the two pushes. Reading the two directories
-- in a fixed order would swap subtrees at a rightmost deletion.
def rows (page peer : Bytes) (xs ys : List Entry) (es : List Event) :
    Option (List Entry) := do
  let [a, b] := es.drop 4 | none
  if sibling peer a then
    let rest ← surviving page xs b
    some (ys ++ rest)
  else if sibling peer b then
    let rest ← surviving page xs a
    some (rest ++ ys)
  else none

def pushed (other : Parts) : Event → Option Parts
  | .call 39 [_, child, .word n] (.fields []) => do
      let q ← number child
      some ⟨[(q, BitVec.ofNat 128 n)], []⟩
  | .call 33 [_, .bytes k] (.fields [])
  | .call 34 [_, .bytes k] (.fields []) => some ⟨[], [k]⟩
  | .call 146 [_, _] (.fields []) => some other
  | _ => none

def assemble (other : Parts) : List Event → Parts
  | [] => ⟨[], []⟩
  | e :: es =>
    let a := assemble other es
    match pushed other e with
    | some b => ⟨b.nodes ++ a.nodes, b.keys ++ a.keys⟩
    | none => a

-- The first result after should_split is from build or build_split.
-- Both the parent and its child writes use those page numbers.
def destinations : Event → Option Joined
  | .call 162 [_] (.tagged 0 [x]) | .call 159 [_] (.tagged 0 [x]) => do
    let p ← target x
    some (.one p)
  | .call 161 [_] (.tagged 0 [.fields [x, .bytes k, y]])
  | .call 160 [_] (.tagged 0 [.fields [x, .bytes k, y]]) => do
    let p ← target x
    let q ← target y
    some (.two p k q)
  | _ => none

def buffers : Direct.Cuts.Buffers → Joined → Option (Direct.Cuts.Buffers × Bytes)
  | .one g, .one p => some (.one ⟨p, g.buf⟩, [])
  | .two g h, .two p k q => some (.two ⟨p, g.buf⟩ ⟨q, h.buf⟩, k)
  | _, _ => none

def retired : Event → Option Request
  | .call 169 [_, x] (.fields []) => do
    let p ← number x
    some ⟨p, .retire⟩
  | _ => none

def final (a : Parts) (last : End) (inputs : List Frame.Input) :
    Option (List Request) :=
  match last with
  | .promote | .short => some []
  | .build g => do
    let (159, p) ← inputs[2]?.bind granted | none
    some [Lift.single a ⟨p, g.buf⟩]

def redirected (r : Redirect) (own : Bool) (buf : Bytes)
    (inputs : List Frame.Input) : Option (List Request) := do
  if r.same then some []
  else if own then
    let some (Frame.Input.event (.call 155 [_, .word i, x, .word 999] (.fields []))) :=
      inputs.reverse[1]? | none
    let q ← number x
    some [⟨r.a.p, r.a.redirect i q⟩]
  else
    let (159, p) ← inputs.reverse[3]?.bind granted | none
    let some (Frame.Input.event (.call 40 [_, .word i, x, .word 999] (.fields []))) :=
      inputs.reverse[4]? | none
    let q ← number x
    let sums := fun j => if j = i then stale else r.a.sum j
    some [⟨p, .buildBranch buf (r.a.ps.set i q) r.a.ks sums⟩]

-- The three sources of requests are the child builder, the parent
-- builder (or update in place), and the calls of conditional_free.
-- Never retire the sibling on the large singleton path.
noncomputable def writes (w : Parent) (p : Page) (op : RepairCall)
    (input : Data) (t : Record) : Option (List Request) := do
  let m := t.body
  let free := m.tail.filterMap retired
  let close := fun a last before => do
    let after ← final a last t.service
    some (before ++ (after ++ free))
  match op, input with
  | .replace own g, .tagged 0 [child] => do
    let q ← number child
    let rs ← redirected (patch w p q g) own g.buf t.service
    some (rs ++ free)
  | .empty last, .tagged 1 [] => close (assemble ⟨[], []⟩ m.pushes) last []
  | .inner page ps ks gs last, _ => do
    let peer := (Pair.mk w page ps ks).data
    let data := assemble peer m.pushes
    let dest ← m.builds[1]?.bind destinations
    let (allocated, _) ← buffers gs dest
    close (w.rebuilt dest) last (allocated.branch data).2
  | .spare xs page single g last, .tagged 2 [.bytes old, sel] => do
    let ids ← positions sel
    let e ← m.pushes[3]?
    let kept ← surviving old xs e
    let .one q ← m.builds[0]?.bind destinations | none
    let l := Leaves.mk w old page ids single q
    close l.exchanged last [⟨q, .buildLeaf g.buf kept⟩]
  | .merge xs ys page _ _ gs _ last, .tagged 2 [.bytes old, _] => do
    let data ← rows old page xs ys m.pushes
    let dest ← m.builds[1]?.bind destinations
    let (allocated, k) ← buffers gs dest
    close (w.rebuilt dest) last (allocated.leaf data k).2
  | _, _ => none

-- Observe an arbitrary successful execution from block zero. Every
-- request is decoded from its own service transcript.
def Charged (b : Bool) (w : Parent) (p : Page) (op : RepairCall)
    (response answer : Data) (changes : List Request) :=
  ∃ input plan t, removed response = some input ∧
    prepare b w p op input = some plan ∧ Executes b w input plan t answer ∧
    writes w p op input t = some changes

end Update.Publish.Trail
