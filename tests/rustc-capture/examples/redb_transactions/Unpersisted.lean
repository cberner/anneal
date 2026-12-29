-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Shards
import SweepTrace

namespace MVCC.Unpersisted
open Reclaim

-- UnpersistedState in page_manager.rs. An absent forward entry has
-- an empty set of pages. The optional index is used for restore, the
-- primary set for every claim, the last set for adoption only.
structure State where
  pages : Nat → Bool
  allocation : Nat → Option Nat
  byId : Nat → List Nat
  post : Nat → Bool

def clear : State :=
  ⟨fun _ => false, fun _ => none, fun _ => [], fun _ => false⟩

def recent (base : Nat) (j : Journal) (p : Nat) :=
  match j p with
  | none => false
  | some a => decide (base < a.born)

def postPage (base : Nat) (j : Journal) (p : Nat) :=
  recent base j p && ((j p).map Allocation.post).getD false

structure Matches (base : Nat) (d : Disk) (s : State) : Prop where
  live : ∀ p, s.pages p = recent base d.journal p
  system : ∀ p, s.post p = postPage base d.journal p
  index : ∀ id p, p ∈ s.byId id ↔ s.allocation p = some id
  once : ∀ id, (s.byId id).Nodup
  stored : ∀ p id, s.allocation p = some id → s.pages p = true ∧
    ∃ a, d.journal p = some a ∧ a.family = .data ∧ a.born = id

def reduced (s : State) (p id : Nat) :=
  (s.byId id).filter fun q => q != p

def tracking (s : State) (p : Nat) :=
  match s.allocation p with
  | none => (false, false)
  | some id => (true, (reduced s p id).isEmpty)

def erase (s : State) (p : Nat) : State :=
  ⟨fun q => if q = p then false else s.pages q,
   fun q => if q = p then none else s.allocation q,
   fun id => if s.allocation p = some id then reduced s p id else s.byId id,
   fun q => if q = p then false else s.post q⟩

def claim (s : State) (p : Nat) :=
  let flags := tracking s p
  (claimed (s.pages p) flags.1 flags.2).map fun removed =>
    (removed, if removed then erase s p else s)

-- On a deferred publication the new pages are the result of draining
-- all the private shards. Tracking may have been disabled, so only
-- record the data pages actually returned by PageTracker::close.
def extend (s : State) (id : Nat) (post : Bool) (pages tracked : List Nat) : State :=
  ⟨fun p => s.pages p || pages.contains p,
   fun p => if tracked.contains p then some id else s.allocation p,
   fun i => if i = id then tracked else s.byId i,
   fun p => s.post p || (post && pages.contains p)⟩

-- There is no adoption on the reversible deferred path. The durable
-- tail clears all pending data even when it had adopted system pages.
def Added (u : Plan) (l : Ledger) (pages tracked : List Nat) :=
  pages.Perm l.members ∧ tracked.Nodup ∧
  (∀ p, p ∈ tracked → p ∈ pages ∧ u.owner p = .data) ∧
  ∀ p, u.adopted p = none

def Law :=
  (∀ base d s, Matches base d s → ∀ p,
    (claim s p = some (true, erase s p) ↔
      ∃ a, d.journal p = some a ∧ base < a.born) ∧
    (s.pages p = false → claim s p = some (false, s)) ∧
    Matches base (release d p) (erase s p) ∧
    (erase s p).post p = false ∧ (erase s p).allocation p = none ∧
    ∀ q, q ≠ p → (erase s p).pages q = s.pages q) ∧
  ∀ size now d, Inventory size now d →
    Matches now d clear ∧
    ∀ base s u l pages tracked, base ≤ now → Matches base d s →
      Issuable now u d l → Added u l pages tracked →
        Matches base (u.install d l) (extend s u.id u.post pages tracked)

end MVCC.Unpersisted
