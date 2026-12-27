-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Work

namespace MVCC.Reclaim
open Pages

-- The free pool records extents when they are returned. It need not
-- have the same decomposition as the regional bitmaps. Before the next
-- grant, Rust can already have coalesced buddies or withdrawn free
-- regions. Likewise take_all drains the shards but leaves sticky bits
-- set. The empty filter in Work.start is just one representative.
def view (h : Work) (xs : Pool) (bits : Nat → Bool) : Work :=
  ⟨⟨⟨h.disk.arena.store, xs⟩, h.disk.journal⟩, { h.ledger with bits }, h.adopted⟩

-- Retain the exact store, journal, epoch, allocation set and adoptions.
-- A stale hit may change the path through contains. Only the result
-- must agree. The pool on the right can make fewer grants after shrink.
inductive Represents (c : Config) (h : Work) : Work → Prop where
  | change (xs : Pool) (bits : Nat → Bool)
      (blocks : Buddy.Prepare h.disk.arena.store h.disk.arena.pool xs)
      (filter : (view h xs bits).ledger.Accurate c.hash) :
      Represents c h (view h xs bits)

-- Permit housekeeping between any two actions, even just after a
-- release. Match every operation on that state with the same operation
-- on the model, including the page number and result of each grant.
inductive Execution (c : Config) (irr : Option Nat) (h : Work) : Work → Prop where
  | nil : Execution c irr h h
  | action {i j} (earlier : Execution c irr h i)
      (last : Action c irr i j) : Execution c irr h j
  | arrange {i j} (earlier : Execution c irr h i)
      (change : Represents c i j) : Execution c irr h j

def Agreement (c : Config) (h k : Work) :=
  k.disk.arena.store = h.disk.arena.store ∧ k.disk.journal = h.disk.journal ∧
  k.ledger.members = h.ledger.members ∧
  (∀ p, k.ledger.uncommitted c.hash p = h.ledger.uncommitted c.hash p ∧
    k.ledger.retire p = h.ledger.retire p) ∧
  ∀ p rest, Buddy.Grant k.disk.arena p rest → Buddy.Grant h.disk.arena p rest

def ViewLaw :=
  (∀ c d id xs bits, Buddy.Prepare d.arena.store d.arena.pool xs →
    Represents c (Work.start d id) (view (Work.start d id) xs bits)) ∧
  ∀ c now id h k, Sound c now id h → Represents c h k →
    Sound c now id k ∧ Agreement c h k ∧
    ∀ irr after, Execution c irr k after →
      ∃ j, Actions c irr h j ∧ Effect c now id irr h j ∧
        Represents c j after ∧ Sound c now id after ∧ Agreement c j after

end MVCC.Reclaim
