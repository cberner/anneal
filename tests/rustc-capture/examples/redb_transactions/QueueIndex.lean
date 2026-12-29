-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageListCodec
import PreSweep

namespace MVCC.QueueIndex
open Reclaim Isolation Isolation.Driver

-- Read the old records presented by the table iterators. For a
-- deferred data scan this is the map copied under the unpersisted
-- mutex. A durable scan sees the persisted entries, including those
-- just written from the previous in-memory vectors.
abbrev File := List (Blob × Blob)
abbrev Vectors := List (Nat × List Nat)

def load : File → Option (List Row)
  | [] => some []
  | (k, v) :: rest =>
    (PageListCodec.stored k v).bind fun row =>
      (load rest).map fun rows => row :: rows

structure Input where
  data : File
  memory : Vectors
  system : File

def Input.user (a : Input) : Durability → Option (List Row)
  | .immediate => load a.data
  | .deferred => some (a.memory.map fun e => ⟨⟨e.1, 0⟩, e.2⟩)

-- Validate order, page identity and row boundaries independently of
-- any choice of cutoff. System payloads, unlike data, may be empty.
def before (a b : Key) :=
  decide (a.id < b.id) || (a.id == b.id && decide (a.part < b.part))

def unique : List Nat → Bool
  | [] => true
  | p :: ps => !ps.contains p && unique ps

def valid (now : Nat) (data : Bool) : List Row → Bool
  | [] => true
  | r :: rs =>
    decide (r.key.id ≤ now) && (!data || !r.pages.isEmpty) &&
      rs.all (fun u => before r.key u.key) && valid now data rs

def check (now : Nat) (f : Family) (rs : List Row) :=
  valid now (match f with | .data => true | .system => false) rs &&
    unique (rs.flatMap Row.pages)

def present (rs : List Row) (id part : Nat) :=
  (rs.any fun r => r.key.id == id && r.key.part == part) = true

def locations (rs : List Row) (p : Nat) :=
  (rs.filter fun r => r.pages.contains p).map Row.key

def retired (d : Disk) (f : Family) (p : Nat) : Option Key :=
  (d.journal p).bind fun a =>
    match a.family, f with
    | .data, .data | .system, .system => a.retired
    | _, _ => none

variable {M : Type}

-- The ghost birth and retirement records agree with the contents
-- of the two trees. Restore splits off later data records. Only
-- non-durable data keys are in the deferred map, without pagination.
def expected (x : World M) (m : Durability) (f : Family) (p : Nat) :=
  (retired x.disk f p).bind fun k =>
    match f with
    | .system => some k
    | .data =>
      if x.source.id < k.id then none
      else match m with
        | .immediate => some k
        | .deferred => if x.window.durable < k.id then some ⟨k.id, 0⟩ else none

def Matches (x : World M) (m : Durability) (f : Family) (rs : List Row) :=
  check x.now f rs = true ∧
    ∀ p, locations rs p = (expected x m f p).toList

structure Loaded (x : World M) (m : Durability) (a : Input)
    (data system : List Row) : Prop where
  first : a.user m = some data
  second : load a.system = some system
  user : Matches x m .data data
  admin : Matches x m .system system

def Published (x : World M) (file : File) (rs : List Row) :=
  load file = some rs ∧ check x.now .data rs = true ∧
    ∀ p, locations rs p = (retired x.disk .data p).toList

def Law :=
  (∀ now f rs, check now f rs = true → RowOrder f rs ∧
    ∀ r, r ∈ rs → r.key.id ≤ now) ∧
  ∀ M (x : World M),
    (∀ m a data system b, Loaded x m a data system →
      b.present = present system → Tables x m b data system) ∧
    ∀ file rs, Published x file rs → Decoded x.disk rs

end MVCC.QueueIndex
