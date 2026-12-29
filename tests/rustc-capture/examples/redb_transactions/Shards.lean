-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BitmapOps
import Work

namespace MVCC.Shards
open Pages BitmapOps

-- UncommittedPages in page_manager.rs. These constants are from the
-- pinned sources. OwnershipCode.Index checks the field order, shifts,
-- multiplier, mask and use of the wrapping result on the 64-bit target.
def shard (p : Nat) := (page p).index % 64

def key (p : Nat) :=
  let x := page p
  x.index ||| (x.region <<< 20) ||| (x.order <<< 59)

def hash (p : Nat) :=
  ((key p * 17380933483125451205) % 18446744073709551616) >>> 50

-- The BTreeSet in each mutex is represented up to permutation. A
-- relaxed or acquire load here reads the last store in the thread.
-- This does not model interference from another writer.
structure State where
  rows : Nat → List Nat
  filter : Plane

def empty : State := ⟨fun _ => [], fun _ _ => false⟩

def has (a : State) (p : Nat) := (a.rows (shard p)).contains p

def contains (a : State) (p : Nat) :=
  if atBit a.filter (hash p) then has a p else false

def flag (f : Plane) (i : Nat) : Plane :=
  if atBit f i then f
  else fun w => if w = i / 64 then edit (f w) (i % 64) true else f w

def insert (a : State) (p : Nat) : State :=
  ⟨fun k => if k = shard p then p :: a.rows k else a.rows k,
    flag a.filter (hash p)⟩

-- free_if_uncommitted tests remove's result, even on a filter miss.
def remove (a : State) (p : Nat) : Bool × State :=
  (has a p,
   ⟨fun k => if k = shard p then (a.rows k).filter (fun q => q != p)
     else a.rows k, a.filter⟩)

def take (a : State) : List Nat × State :=
  ((List.range 64).flatMap a.rows, ⟨fun _ => [], a.filter⟩)

structure Matches (a : State) (l : Ledger) : Prop where
  accurate : l.Accurate hash
  unique : ∀ k, (a.rows k).Nodup
  member : ∀ k p, p ∈ a.rows k ↔ k = shard p ∧ p ∈ l.members
  bits : ∀ i, atBit a.filter i = l.bits i

def Law :=
  (∀ p, shard p < 64 ∧ hash p / 64 < 256) ∧
  (∀ epoch, Matches empty (Ledger.empty epoch)) ∧
  ∀ a l, Matches a l →
    ((take a).1.Perm l.members ∧ Matches (take a).2 l.drain) ∧
    ∀ p,
      l.uncommitted hash p = some (contains a p) ∧
      (contains a p = true ↔ p ∈ l.members) ∧
      (contains a p = false → Matches (insert a p) (l.insert hash p)) ∧
      Matches (remove a p).2 (l.remove p) ∧
      l.retire p = some (if (remove a p).1 then .freed else .deferred)

end MVCC.Shards
