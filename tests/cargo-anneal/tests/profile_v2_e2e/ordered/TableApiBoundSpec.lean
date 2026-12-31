-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableApiOpenSpec

namespace TableApi
open Spec Dispatch Point

-- The inner cursor handle denotes the exact focused path in Scan.Trace.
-- An empty root instead builds a cursor containing None and never seeks.
def inner := Data.token 3

def publicCursor (slot : Data) := Data.fields [.fields [slot], transaction, unit]

def offset : Gap Bytes → Data
  | .start => .tagged 0 []
  | .past => .tagged 1 []
  | .before k => .tagged 2 [.bytes k]
  | .afterKey k => .tagged 3 [.bytes k]

def target (isUpper : Bool) (k : Endpoint Bytes) :=
  if isUpper then upper k else lower k

def cloneStore : Event := ⟨.cloneResolver, [resolver], resolver⟩

def positioning (sum : Nat) (p : Page) (g : Gap Bytes) (out : Data) : List Event :=
  [cloneStore, ⟨.newCursor, [number p, resolver, (request sum).hint], inner⟩,
   ⟨.position, [inner, offset g], out⟩]

def bounds (hi : Bool) (h : Handles) (root tree a : Data) (events : List Event)
    (slot : Data) :=
  let read := if hi then Method.readUpperBound else .readLowerBound
  let write := if hi then Method.writeUpperBound else .writeLowerBound
  let out := ok (publicCursor slot)
  Run read [TableRead.table h.name tree, a] (events ++ [retain]) out ∧
  Run write [writer h root, a] (opening h root (ok tree) ++ events ++ [borrowTx]) out ∧
  ∀ e, Run write [writer h root, a] (opening h root (err e)) (err e)

def refused (hi : Bool) (h : Handles) (root tree a : Data) (events : List Event)
    (e : Data) :=
  let read := if hi then Method.readUpperBound else .readLowerBound
  let write := if hi then Method.writeUpperBound else .writeLowerBound
  Run read [TableRead.table h.name tree, a] events (err e) ∧
  Run write [writer h root, a] (opening h root (ok tree) ++ events) (err e)

def EmptyBound (hi f : Bool) (h : Handles) (sum : Nat) (a : Endpoint (Key f)) :=
  bounds hi h absent (receiver (request sum).hint absent absent) (input f a)
    [cloneStore] absent

def LiveBound (hi f : Bool) (h : Handles) (sum : Nat) (a : Endpoint (Key f))
    (r : Snapshot) (n : Nat) :=
  let root := present (header (request sum) r.page n)
  let tree := cached (request sum) r n
  let events := positioning sum r.page (target hi (encoded f a))
  bounds hi h root tree (input f a) (events (ok unit)) (present inner) ∧
    ∀ e, refused hi h root tree (input f a) (events (err e)) e

-- A successful seek partitions all rows, not just rows whose keys were
-- present in the query. In particular, lower and upper agree on a miss
-- and place comparator-equal keys on opposite sides for Included.
def Positioned (w : Scan.World) (d : Nat) (t : View) (g : Gap Bytes) :=
  let p := t.root
  Scan.Trace w .newCursor [.number p, .resolver, .hint] (.live []) (.live [])
    (Scan.fresh p) [] ∧
  ∃ x l r, t.rows = l ++ r ∧ Scan.Cut w.cmp g l r ∧
    Scan.AtGap w.cfg w.store d t x l r ∧ Scan.Down w g p x ∧
    let args := [Scan.Data.mutable (Scan.fresh p), Scan.gap g]
    ((∃ done, Scan.Trace w .seek args (.live []) (.live done)
      (Scan.ok Scan.unit) [Scan.cursor p x]) ∨
    ∃ done q path, w.allow done q = false ∧
      Scan.Trace w .seek args (.live []) (.failed done q) (Scan.err (.failure q))
        [Scan.cursorValue p path Scan.absent true])

def BoundLaw := ∀ f c cmp, Types f c → KeyOrder c cmp → ∀ s allow d t,
  Update.Valid c s d t → (Update.rows t).length < 2 ^ 64 → ∀ h sum hi a,
    Scan.Legal c (encoded f a) →
    let g := target hi (encoded f a)
    let w : Scan.World := ⟨c, s, cmp, Scan.probes f c cmp, allow⟩
    match t with
    | none => Empty (request sum) f ∧ EmptyBound hi f h sum a ∧ Scan.Cut cmp g [] []
    | some v => ∃ page, s v.root = some page ∧
        let r : Snapshot := ⟨v.root, page⟩
        Created (request sum) f r v.rows.length ∧ LiveBound hi f h sum a r v.rows.length ∧
          Positioned w d v g

end TableApi
