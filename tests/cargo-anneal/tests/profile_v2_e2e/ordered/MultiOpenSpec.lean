-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiWalkSpec

namespace TableProgress.Multi
open Spec Dispatch Point TableApi

-- The decoder receives the value guard and the bytes it spans.
-- Inline member guards use absolute positions on that same page.
-- The storage format supplies the count, member spans and subtree
-- header. No completed call or iterator is supplied.
inductive Group (f : Bool) where
  | leaf (key : Nat → Data) (n : Nat) (fits : n < bias)
  | branch (i : Image f (some 0)) (t : View) (sum : Nat) (source : i.source = some t)
      (fits : (i.rows .unbounded .unbounded).length < 2 ^ 64)

variable {f : Bool}

def pool := Pool.mk [] absent (.token 4) absent

def collectionGuard (g : Scan.Guard) (bs : Bytes) :=
  guardAt ⟨g.page, bs⟩ g.valueLo g.valueHi

def held (g : Scan.Guard) (bs : Bytes) := (collectionGuard g bs).repr

def embedded (f : Bool) (g : Scan.Guard) (bs : Bytes) : Leaf :=
  ⟨held g bs, .page bs, .range (g.valueLo + 1) g.valueHi, .column (fieldWidth f)⟩

def initial (g : Scan.Guard) (bs : Bytes) : Group f → Data
  | .leaf _ n _ => values pool (inlineState (window (embedded f g bs) 0 n)) n
  | .branch i _ _ _ _ => values pool subtree (i.rows .unbounded .unbounded).length

def leafInputs (l : Leaf) := [l.collection, l.fixed, Data.column (some 0)]

def leafCalls (l : Leaf) (span : Data) (raw : Bytes) (n : Nat) : List TableApi.Event :=
  let leaf := Data.bytes (raw.drop 1)
  let view := Data.fields [leaf, l.fixed, .column (some 0)]
  [get .arcView l.collection (.fields [l.page, span]), get .inlineRange span l.span,
   ⟨.sliceIndex, [l.page, l.span], leaf⟩,
   ⟨.accessor, [leaf, l.fixed, .column (some 0)], view⟩,
   get .pairCount view (.word n), get .signedIndex (.word n) (Point.ok (.word (bias + n)))]

def allocate : List TableApi.Event :=
  [⟨.closedTracker, [], pool.tracker⟩, get .newArc pool.tracker pool.tracker,
   ⟨.makePath, [], .vector []⟩]

def openArgs (v : Data) := [v, transaction, resolver]

def startLeaf (l : Leaf) (raw : Bytes) (n : Nat) : List TableApi.Event :=
  let w := window l 0 n
  [get .collectionValue l.collection (.bytes raw), get .collectionType (.bytes raw) (.tagged 0 []),
   ⟨.fixed, [], l.fixed⟩, ⟨.newLeafKeys, leafInputs l, w⟩, get .inlineCount w (.word n)] ++ allocate

def unbounded := Data.tagged 2 []

def startTree (v : Data) (raw : Bytes) (t : View) (sum n : Nat) (reply : Data) :
    List TableApi.Event :=
  let root := TreeFlow.num t.root
  let load := get .collectionValue v (.bytes raw)
  [load, get .collectionType (.bytes raw) (.tagged 1 []), load,
   get .collectionRoot (.bytes raw) (.fields [root, .word sum, .word n]),
   ⟨.membersFromBounds, [unbounded, unbounded, present root, resolver, .tagged 0 []], reply⟩]

def finishTree (v : Data) (raw : Bytes) (n : Nat) : List TableApi.Event :=
  [get .collectionValue v (.bytes raw), get .collectionSize (.bytes raw) (.word n),
   get .newBox boxed boxed] ++ allocate

-- The only call on the fallible branch is from_bounds. The pinned
-- implementation does not read a page until next/next_back. Prove
-- that exact lazy start, as well as residual propagation in its caller.
def Created (i : Image f (some 0)) (t : View) :=
  let u := Scan.bound .unbounded
  let ready := Scan.opened t.root .unbounded .unbounded .pending .pending
  Scan.Trace i.world .fromBounds [u, u, Scan.present (.number t.root), .resolver, .hint]
    (.live []) (.live []) (Scan.ok ready) [] ∧
  Scan.Starts i.world i.source .unbounded .unbounded ready ∧
  ∀ v, Scan.Starts i.world i.source .unbounded .unbounded v → v = ready

def Constructed (g : Scan.Guard) (bs raw : Bytes) (group : Group f) :=
  let args := openArgs (held g bs)
  let result := Point.ok (initial g bs group)
  match group with
  | .leaf _ n _ =>
    let l := embedded f g bs
    Returns .newLeafKeys (leafInputs l) (leafCalls l (.range g.valueLo g.valueHi) raw n)
      (window l 0 n) ∧ Run .collection args (startLeaf l raw n) result
  | .branch i t sum _ _ =>
    let n := (i.rows .unbounded .unbounded).length
    let start := startTree (held g bs) raw t sum n
    Created i t ∧ Run .collection args
      (start (Point.ok boxed) ++ finishTree (held g bs) raw n) result ∧
      ∀ err, Run .collection args (start (Point.err err)) (Point.err err)

def Targets (front back ctor branch range leaf keys : Instance) (items : List Scan.Instance) :=
  front.targets[9]? = some (14, ctor.name) ∧ back.targets[9]? = some (14, ctor.name) ∧
  ctor.method = .collection ∧ keys.method = .newLeafKeys ∧ leaf.method = .newInline ∧
  branch.method = .newSubtree ∧ range.method = .openMembers ∧
  ctor.targets[5]? = some (7, keys.name) ∧ ctor.targets[6]? = some (8, leaf.name) ∧
  ctor.targets[8]? = some (11, range.name) ∧ ctor.targets[13]? = some (18, branch.name) ∧
  ∃ name, range.targets[1]? = some (1, name) ∧ Scan.Named items 51 .fromBounds name

structure Opening : Prop where
  words : Targets Mir.words177 Mir.words174 Mir.words196 Mir.words197 Mir.words198
    Mir.words201 Mir.words202 Scan.Mir.memberWords
  slices : Targets Mir.slices177 Mir.slices174 Mir.slices196 Mir.slices197 Mir.slices198
    Mir.slices201 Mir.slices202 Scan.Mir.memberSlices
  builds : ∀ f g bs raw (group : Group f), Constructed g bs raw group

end TableProgress.Multi
