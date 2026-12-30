-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OrderedTrees

namespace MVCC.TypedBounds
open Isolation PublicMap TableBytes TreeStorage OrderedCalls OrderedTrees

abbrev Slice := OrderedTrees.Key
abbrev End := Spec.Endpoint Slice
abbrev Item := Slice × Spec.Bytes

def bound : End → Bound
  | .unbounded => .unbounded
  | .included k => .included k.bytes
  | .excluded k => .excluded k.bytes

def pair (p : Item) : Entry := (p.1.bytes, decode p.2)

def results (xs : List Item) (rev : Bool) :=
  (if rev then xs.reverse else xs).map pair

-- M3 captures the Rust Range and RangeFull constructors. The encoded
-- endpoint interface below supports all nine combinations of bounds.
inductive Input where
  | between (a b : Slice)
  | all

def Input.arg : Input → Scan.Typed.Input
  | .between a b => .slice (encode a.bytes) (encode b.bytes)
  | .all => .all false

def Input.lo : Input → Bound
  | .between a _ => .included a.bytes
  | .all => .unbounded

def Input.hi : Input → Bound
  | .between _ b => .excluded b.bytes
  | .all => .unbounded

-- Run new and encode_bounds before the first step. Both capture
-- profiles must return the cursor for this very page resolver. The
-- guard sequence also has to be the one seen by the public range call.
def Opened (f : File) (s : Store) (v : Option Spec.View) (q : Input) :=
  let w := reader f s
  ∀ rev ds, ∃ start, ∃ raw : List Scan.Data,
    (∀ tb, Scan.Typed.Opens (Scan.Typed.program tb) q.arg w v start) ∧
    raw.map (observe f s) =
      (consume (scan (DirectoryMap.rows v) q.lo q.hi rev) ds).map some ∧
    (∀ out, RangeCall f s v q.lo q.hi rev ds out ↔ out = raw) ∧
    ∀ tb cur out, Scan.Typed.Opens (Scan.Typed.program tb) q.arg w v cur →
      (Scan.Calls w cur (.live []) (ds.map (PublicScan.side rev)) out ↔ out = raw)

-- Read both sides with independently constructed guards, using the
-- very keys whose encodings M3's point and range calls consume.
structure Both (f : File) (v : Option Spec.View) (s t : Store) : Prop where
  represents : Ordered.Represents codec v
  opens : ∀ q, Opened f s v q ∧ Opened f t v q
  get : ∀ k, let found := Ordered.atKey codec v k
    Points f s v k.bytes (found.map decode) ∧ Points f t v k.bytes (found.map decode) ∧
    ∀ bs, found = some bs → (decode bs).length < 2 ^ 63
  range : ∀ lo hi : End, ∃ ys : List Item,
    ys.Pairwise (fun p q => codec.lt p.1 q.1) ∧
    (∀ k value, (k, value) ∈ ys ↔ Ordered.atKey codec v k = some value ∧
      codec.fromKey k lo ∧ codec.toKey k hi) ∧
    (∀ p, p ∈ ys → (pair p).2.length < 2 ^ 63) ∧
    ∀ rev, Ranges f s v (bound lo) (bound hi) rev (results ys rev) ∧
      Ranges f t v (bound lo) (bound hi) rev (results ys rev)

-- The two calls need only retain the same logical view. Even their
-- root headers and addresses of unrelated pages can differ.
def Law :=
  ∀ (f : File) s t left right h j v, Holds f.format s left h v →
    Holds f.format t right j v → Both f v s t

end MVCC.TypedBounds
