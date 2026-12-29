-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterPins
import SaveCode

namespace MVCC.LivePins
open Reclaim ReaderCounts

variable {M : Type}

-- Both savepoint kinds contribute to live_read_transactions. Only
-- persistent savepoints also contribute to the persistent sub-count.
-- An invalidated ephemeral handle stays here until its destructor runs.
def saved (id : Nat) (own : Bool) : List (Savepoint M) → Nat
  | [] => 0
  | p :: ps =>
    if p.snap.id = id ∧ p.persistent = own then saved id own ps + 1
    else saved id own ps

def other (s : Saves M) (base : Nat) (keys : List Nat) : Other :=
  ⟨fun id => saved id false s.live + (if id = base then keys.length else 0),
   fun id => saved id true s.live⟩

def refs (r : Readers M) (s : Saves M) (base : Nat) (keys : List Nat) :=
  live r (other s base keys)

-- Drop a batch of ephemeral guards at one transaction id. Usually
-- one, but the proof permits any multiplicity. Every drop still makes
-- the last-lock decision using the persistent sub-count at this id.
def ephemeral (k : Nat) : Nat → Nat → Option Nat
  | 0, n => some n
  | amount + 1, n => (last k n).bind (ephemeral k amount)

-- A committed deletion or aborted creation drops the database's
-- reference. No second active-byte release occurs on this path.
def permanent : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, n, k => some (n, k)
  | amount + 1, n, k =>
    (decrement n).bind fun m => (ReadCode.previous k).bind (permanent amount m)

def Released (r : Readers M) (base : Nat) (keys : List Nat) (s : Saves M) :=
  let before := other s base keys
  (∀ name id,
    let t := s.drop name
    let gone := s.live.filter fun p => !(p.persistent || p.name != name)
    let after := other t base keys
    after.persistent id = before.persistent id ∧
      ephemeral (before.persistent id) (saved id false gone) (total r before id) =
        some (total r after id)) ∧
  ∀ commit id,
    let t := s.settle commit
    let gone := s.live.filter fun p => !(s.kept commit p)
    let after := other t base keys
    after.active id = before.active id ∧
      permanent (saved id true gone) (total r before id) (before.persistent id) =
        some (total r after id, after.persistent id)

def Law :=
  SaveCode.Pins ∧ SaveCode.Drop ∧
  ∀ (M : Type) (r : Readers M) (s : Saves M) base keys work,
    let others := other s base keys
    let active := r.count base + saved base false s.live
    let k := others.persistent base
    let pending := WriterPins.initial base keys work active k
    total r others base = pending.refs ∧
    (∀ (v : Snapshot M) own,
      pin others v.id (refs r s base keys) = some (refs r (s.add v own) base keys) ∧
      let now := other (s.add v own) base keys
      ReadCode.activeLocks (total r now v.id) (now.persistent v.id) =
        some (r.count v.id + others.active v.id + if own then 0 else 1)) ∧
    Released r base keys s ∧
    ∀ id, refs r s base keys id ≠ none ↔
      id ∈ r.keys ++ s.pins.map Snapshot.id ++ keys.map (fun _ => base)

end MVCC.LivePins
