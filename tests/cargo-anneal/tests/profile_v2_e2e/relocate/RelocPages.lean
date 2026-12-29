-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Spec

namespace Reloc
open Spec

-- The map and the uncommitted set can cover several trees. The grants
-- below are for this tree only, even for requests outside a visited path.
structure Plan where
  request : Page → Option Page
  uncommitted : Page → Bool

def extent (c : Config) (p : Page) := c.pageSize * 2 ^ p.order

def Plan.mapKey (r : Plan) (p : Page) := (r.request p).isSome = true
def Plan.setKey (r : Plan) (p : Page) := r.uncommitted p = true

-- Both no_std collections compare starting addresses. Require each
-- collection's keys to be valid and disjoint from one another and the
-- live pages, allowing an exact match. A removal shrinks the set, so
-- safety against all initial keys suffices throughout the recursion.
def SeparateKeys (keys : Page → Prop) (ps : List Page) : Prop :=
  ∀ p, keys p → p.valid ∧ ∀ a, (a ∈ ps ∨ keys a) → p = a ∨ separate p a

structure Grants (c : Config) (s : Store) (r : Plan) (ps : List Page) : Prop where
  mapKeys : SeparateKeys r.mapKey ps
  setKeys : SeparateKeys r.setKey ps
  reserved : ∀ p, p ∈ ps → ∀ q, r.request p = some q →
    q.valid ∧ q.order = p.order ∧ r.uncommitted q = true ∧
    (∃ bs, s q = some bs ∧ bs.length = extent c q) ∧
    ∀ a, a ∈ ps → separate q a
  disjoint : ∀ p, p ∈ ps → ∀ a, a ∈ ps → separate p a →
    ∀ q b, r.request p = some q → r.request a = some b → separate q b

-- PageNumber::cmp multiplies the page index by 2^order in u32 and
-- compares the starting offsets in a region. Equal offsets must imply
-- equal order. The lookup contract requires this even on a miss.
def KeyFits (p : Page) : Prop :=
  p.valid ∧ 2^p.order < 2^32 ∧ p.start < 2^32

def CanCompare (keys : Page → Prop) (p : Page) : Prop :=
  KeyFits p ∧ ∀ key, keys key →
    KeyFits key ∧ (p.region = key.region → p.start = key.start → p = key)

def CanLookup (r : Plan) := CanCompare r.mapKey
def CanRemove (r : Plan) := CanCompare r.setKey

-- Count calls within this invocation. A queued page contributes one entry
-- to the shared vector, irrespective of earlier contents or insertion order.
-- An installed page is a writable buffer returned to the page store.
-- The frame is over logical page numbers. Bytes at an invalid number
-- or an overlapping alias have no interpretation as a physical read.
structure Cell where
  bytes : Option Bytes
  reads : Nat
  installed : Nat
  freed : Nat
  queued : Nat

abbrev Memory := Page → Cell

def initial (s : Store) : Memory := fun p => ⟨s p, 0, 0, 0, 0⟩
def store (m : Memory) : Store := fun p => (m p).bytes

def put (m : Memory) (p : Page) (x : Cell) : Memory :=
  fun q => if q.region = p.region ∧ q.index = p.index ∧ q.order = p.order
    then x else m q

def fetch (m : Memory) (p : Page) := put m p { m p with reads := (m p).reads + 1 }
def install (m : Memory) (p : Page) (bs : Bytes) :=
  put m p { m p with bytes := some bs, installed := (m p).installed + 1 }
def release (m : Memory) (p : Page) :=
  put m p { m p with bytes := none, freed := (m p).freed + 1 }
def enqueue (m : Memory) (p : Page) :=
  put m p { m p with queued := (m p).queued + 1 }

-- A grant alone cannot change the effective address. It matters only on
-- a path of requested moves from the root. The visit rule below checks
-- this against the child numbers decoded from the original bytes.
def selected (r : Plan) (m : Memory) (p : Page) :=
  if (m p).reads = 1 then r.request p else none

def address (r : Plan) (m : Memory) (p : Page) :=
  (selected r m p).getD p

def checksumAt (i : Nat) := 8 + 16 * i
def numberAt (count i : Nat) := 8 + 16 * count + 8 * i
def count (bs : Bytes) := readNat 2 (bs.drop 2) + 1
def children (bs : Bytes) :=
  readNumbers (count bs) ((bs.drop 8).drop (16 * count bs))

-- The DEFERRED sentinel is a 128-bit word. No hash computation or
-- assumption about the previous checksums is involved.
def deferred := little 16 999

def Slots (r : Plan) (m : Memory) (p : Page) (bs out : Bytes) : Prop :=
  (bs.headD 0).toNat = 2 →
    ∀ i q, (children bs)[i]? = some q →
      (m q).reads = (if (selected r m p).isSome then 1 else 0) ∧
      (out.drop (checksumAt i)).take 16 =
        (if (selected r m q).isSome then deferred
         else (bs.drop (checksumAt i)).take 16) ∧
      (out.drop (numberAt (count bs) i)).take 8 = (address r m q).encode

def retired (r : Plan) (s : Store) (p : Page) : Cell :=
  if r.uncommitted p then ⟨none, 1, 0, 1, 0⟩
  else ⟨s p, 1, 0, 0, 1⟩

structure PageResult (r : Plan) (s : Store) (m : Memory) (p : Page) : Prop where
  once : (m p).reads ≤ 1
  source : m p = if (selected r m p).isSome then retired r s p
    else ⟨s p, (m p).reads, 0, 0, 0⟩
  grant : ∀ q, r.request p = some q →
    m q = if (m p).reads = 1 then ⟨store m q, 0, 1, 0, 0⟩ else initial s q
  image : ∀ bs, s p = some bs →
    Copied (address r m) bs (store m (address r m p)) ∧
    ∃ out, store m (address r m p) = some out ∧ Slots r m p bs out

def Touch (r : Plan) (ps : List Page) (q : Page) : Prop :=
  q ∈ ps ∨ ∃ p, p ∈ ps ∧ r.request p = some q

-- Ancestors are nearest first. Follow the original numbers regardless of
-- the relocation request. The same path can therefore describe a page
-- below an unmapped branch.
inductive Path (s : Store) (root : Page) : List Page → Page → Prop where
  | root_ : Path s root [] root
  | child {ps p bs} {i : Nat} {q} : Path s root ps p → s p = some bs →
      (bs.headD 0).toNat = 2 → (children bs)[i]? = some q →
      Path s root (p :: ps) q

structure Result (c : Config) (s : Store) (r : Plan) (h : Nat) (t : View)
    (m : Memory) : Prop where
  root : (m t.root).reads = 1
  page : ∀ p, p ∈ t.pages → PageResult r s m p
  frame : ∀ q, ¬Touch r t.pages q → m q = initial s q
  paths : ∀ p, p ∈ t.pages → ∃ ps, Path s t.root ps p
  visits : ∀ ps p, Path s t.root ps p → p ∈ t.pages ∧
    ((m p).reads = 1 ↔ ∀ a, a ∈ ps → (r.request a).isSome = true)
  routes : ∀ ps p, Path s t.root ps p →
    Path (store m) (address r m t.root) (ps.map (address r m)) (address r m p)
  unchanged : r.request t.root = none → ∀ p, store m p = s p
  moved : Moved s (store m) (address r m) t.pages
  valid : WellFormedTree c (store m) h (relocate (address r m) t)
  rows : (readTree c (store m) (h + 1) (address r m t.root)).map View.rows =
    some t.rows
  orderedRows : Transitive c → ordered c t.rows
  access : ∀ cmp, KeyOrder c cmp →
    (∀ k, readKey c (store m) cmp (h + 1) (some (address r m t.root)) k =
      some (t.get k)) ∧
    ∀ lo hi rev, readRange c (store m) cmp (h + 1) (address r m t.root)
      lo hi rev = readRange c s cmp (h + 1) t.root lo hi rev

end Reloc
