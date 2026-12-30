-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PoolFrames
import EditFrames

namespace MVCC.PageCalls
open Pages Reclaim
open MemoryOps (State)
open PageTracking (Policy update)

-- Local evidence supplied by a data-page client. Inspect the records
-- before consuming a tracker result or distinguishing the two ways
-- a page can disappear from the private cache.
def Reserve (x : State) (p : Nat) (t : Policy) :=
  ∃ a, PoolFrames.Reserve x true p a ∧ a.result x true p = some t

def Edit (x : State) (p : Nat) (site : Gates.Site) (fit : Bool) :=
  ∃ s, EditFrames.Bound x p site fit s

def Removed (x : State) (p : Nat) (immediate : Bool) :=
  ∃ s, RetireFrames.Bound x.privateSet p s ∧ RetireFrames.released s = some immediate

def Release (x : State) (p : Nat) (t : Policy) :=
  ∃ a, PoolFrames.Recycle x true a ∧ a.result x true p = some t

def Decisions (x : State) (p : Nat) :=
  (∀ t, Reserve x p t ↔ update true true p x.user = some t) ∧
  (∀ site fit, Edit x p site fit ↔ MemoryOps.allowed x p site fit = some .edit) ∧
  (∀ b, Removed x p b ↔ (Shards.remove x.privateSet p).1 = b) ∧
  ∀ t, Release x p t ↔ update true false p x.user = some t

-- Tie the bitmap to the sharded set. Issuing the candidate proves
-- the precondition for a successful BTreeSet::insert. A protected
-- page cannot take the edit or immediate-release path.
structure Checked (c : Config) (id : Nat) (h : Work) (x : State) (p : Nat) : Prop where
  granted : ∀ b pool a, BitmapPool.Issue (x.arena h) x.bitmap p b pool →
    PoolFrames.Reserve x true p a →
    Buddy.Grant h.disk.arena p pool ∧ p ∉ h.ledger.members ∧
    ReaderFrames.Completed a.record (ShardFrames.record p)
      x.privateSet (Shards.insert x.privateSet p)
  edit : ∀ site fit, Edit x p site fit →
    p ∈ h.ledger.members ∧ ∀ v, Image c.links h.disk v → Cow.Exclusive (c.scope id v) h.heap p
  release : ∀ b, Removed x p b → h.ledger.retire p = some (if b then .freed else .deferred)
  held : ∀ v, Image c.links h.disk v → Reach c.links h.disk.arena.store (seed v.root) p →
    Removed x p false ∧ ¬Removed x p true ∧ ∀ site fit, ¬Edit x p site fit

def Law :=
  (∀ x p, Decisions x p) ∧
  ∀ c now id h x, Sound c now id h → MemoryOps.Aligned c h x →
    ∀ p, Checked c id h x p

end MVCC.PageCalls
