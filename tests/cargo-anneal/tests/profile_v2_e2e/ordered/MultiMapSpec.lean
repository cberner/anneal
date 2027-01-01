-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiGroupSpec
import TableApiOpenSpec

namespace TableProgress.Multi.Map
open Spec Dispatch Point TableApi

abbrev Rows := List (Bytes × List Bytes)

def pairs : Rows → Nat
  | [] => 0
  | (_, xs) :: rest => xs.length + pairs rest

-- A missing group is the only representation of the empty set.
def slot (k : Bytes) (xs : List Bytes) (rest : Rows) :=
  if xs.isEmpty then rest else (k, xs) :: rest

def atKey (k : Bytes) : Rows → List Bytes
  | [] => []
  | (q, xs) :: rest => if k = q then xs else atKey k rest

-- Use a distinct handle for each external service. Updates mutate the
-- storage behind a handle. The count lives in the receiver itself.
def directory := Data.token 5
def allocator := Data.token 6
def queue := Data.token 7
def tracker := Data.token 8
def write (n : Nat) := Data.fields
  [unit, .word n, transaction, queue, tracker, directory, allocator, unit]
def read (n : Nat) := Data.fields [unit, directory, .word n, resolver, transaction, unit]

def size (n : Nat) :=
  Run .groupReadLen [read n] [] (Point.ok (.word n)) ∧
  Run .groupWriteLen [write n] [] (Point.ok (.word n)) ∧
  Run .groupReadEmpty [read n] [] (Point.ok (.test (n = 0))) ∧
  Run .groupWriteEmpty [write n] [] (Point.ok (.test (n = 0)))

def resolve := get .resolver allocator resolver
def cloneMem := get .cloneResolver resolver resolver
def emptyMembers : TableApi.Event :=
  ⟨.membersFromBounds, [unbounded, unbounded, absent, resolver, .tagged 0 []], Point.ok boxed⟩

def emptyValue := values pool subtree 0

def lookupCall (op : Service) (k out : Data) : TableApi.Event :=
  ⟨op, [directory, k], Point.ok out⟩

def Gets (n : Nat) (k out : Data) (rs ws : List TableApi.Event) :=
  Run .groupReadGet [read n, k] rs (Point.ok out) ∧
  Run .groupGetOwned [read n, k] (rs ++ [TableApi.retain]) (Point.ok (persistent out)) ∧
  Run .groupWriteGet [write n, k] ws (Point.ok out)

def Missing (n : Nat) (k : Data) :=
  let reserve := get .newBox boxed boxed :: allocate
  Gets n k emptyValue
    ([lookupCall .get k absent, cloneMem, emptyMembers, TableApi.retain] ++ reserve)
    ([borrowTx, lookupCall .groupGet k absent, resolve, emptyMembers] ++ reserve) ∧
  metadata emptyValue 0 ∧ Finished pool subtree 0 ∧
  ∀ d, unchanged pool subtree d 0 (boxCall d) boxed absent

variable {f : Bool}

-- The format service locates the actual absolute member spans. Require
-- the bytes at each such span to agree with the same ordered list used
-- for edits, even when two groups have identical payloads.
def Represents (g : Scan.Guard) (bs : Bytes) (xs : List Bytes) : Group f → Prop
  | .leaf key n _ =>
    n = xs.length ∧ ∀ j v, xs[j]? = some v → ∃ off,
      g.valueLo < off ∧ off + v.length ≤ g.valueHi ∧
      (bs.drop off).take v.length = v ∧
      key j = Update.oldGuard (.tagged 3 [.page bs]) off v.length absent
  | .branch i _ _ _ _ =>
    i.rows .unbounded .unbounded = xs.map fun x => (x, [])

def Hit (n : Nat) (k : Data) (g : Scan.Guard) (bs raw : Bytes)
    (group : Group f) (xs : List Bytes) :=
  let guard := held g bs
  let v := initial g bs group
  let build : TableApi.Event := ⟨.collection, [guard, transaction, resolver], Point.ok v⟩
  Constructed g bs raw group ∧
    Gets n k v [lookupCall .get k (present guard), TableApi.retain, cloneMem, build]
      [borrowTx, lookupCall .groupGet k (present guard), resolve, build] ∧
    metadata v xs.length ∧ ∀ ds, Visit g bs ds group

def rangeCall (op : Service) (lo hi : Endpoint Bytes) : TableApi.Event :=
  ⟨op, [directory, Scan.Typed.limit lo, Scan.Typed.limit hi], Point.ok handle⟩

def Opens (n : Nat) (q : Data) (lo hi : Endpoint Bytes) (r w owned : Method) :=
  let rs := [rangeCall .range lo hi, TableApi.retain, cloneMem]
  Run r [read n, q] rs (Point.ok outer) ∧
  Run owned [read n, q] (rs ++ [TableApi.retain]) (Point.ok (persistent outer)) ∧
  Run w [write n, q] [rangeCall .groupRange lo hi, borrowTx, resolve] (Point.ok outer)

def All (n : Nat) :=
  Opens n unit .unbounded .unbounded .groupReadRangeAll .groupWriteRangeAll
    .groupRangeOwnedAll ∧
  Run .groupReadIter [read n] [rangeCall .range .unbounded .unbounded,
    TableApi.retain, cloneMem] (Point.ok outer) ∧
  Run .groupWriteIter [write n] [rangeCall .groupRange .unbounded .unbounded,
    borrowTx, resolve] (Point.ok outer)

def Bounds (n : Nat) (f : Bool) (a b : Endpoint (Key f)) :=
  Opens n (.fields [input f a, input f b]) (encoded f a) (encoded f b)
    .groupReadRangePair .groupWriteRangePair .groupRangeOwnedPair

def Half (n : Nat) (f : Bool) (a b : Key f) :=
  Opens n (.fields [value f a, value f b]) (.included (bytes f a)) (.excluded (bytes f b))
    .groupReadRange .groupWriteRange .groupRangeOwned

-- The outer store supplies encoded collections. Only the format and
-- storage bindings are inputs, never an iterator response or a run.
structure Snapshot (f : Bool) where
  image : Image f none
  decode : Point.Guard → Bytes → Group f
  contents : Bytes → List Bytes
  members : Config
  lawful : ∀ e, e ∈ image.rows .unbounded .unbounded →
    contents e.2 ≠ [] ∧ (contents e.2).Pairwise members.lt
  format : ∀ g bs e, Scan.Backed image.world g e → image.store g.page = some bs →
    Represents g bs (contents e.2) (decode (collectionGuard g bs) e.2)

def Snapshot.rows (s : Snapshot f) : Rows :=
  (s.image.rows .unbounded .unbounded).map fun e => (e.1, s.contents e.2)

def Reads (s : Snapshot f) :=
  let n := pairs s.rows
  size n ∧ All n ∧ (∀ a b, Half n f a b) ∧
  (∀ a b, Bounds n f a b ∧
    (Scan.Legal s.image.cfg (encoded f a) → Scan.Legal s.image.cfg (encoded f b) →
      ∀ plan ds, Walk s.image (encoded f a) (encoded f b) (groups s.decode plan) ds)) ∧
  ∀ k : Key f, let q := bytes f k
    let xs := atKey q s.rows
    (xs = [] → Missing n (value f k)) ∧
    ∀ g bs raw, Scan.Backed s.image.world g (q, raw) → s.image.store g.page = some bs →
      Spec.lookup q (s.image.rows .unbounded .unbounded) = some raw →
        Hit n (value f k) g bs raw (s.decode (collectionGuard g bs) raw) xs

end TableProgress.Multi.Map
