-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BitmapPool
import Shards
import PageTracking
import Gates
import Cleanup

namespace MVCC.MemoryOps
open Pages Reclaim PageTracking

structure State where
  bitmap : BitmapOps.Grid
  free : Pool
  privateSet : Shards.State
  user : Policy
  -- The data vector begins with the pages requeued by the last
  -- restore. System pages survive a reset of the user table.
  restored : List Nat
  deferred : List Nat
  metadata : List Nat

-- The bitmap and the model can have different free decompositions.
-- The filter can retain stale hits even after the ledger is drained.
def State.arena (x : State) (h : Work) : Arena :=
  ⟨h.disk.arena.store, x.free⟩

structure Aligned (c : Config) (h : Work) (x : State) : Prop where
  hash : c.hash = Shards.hash
  blocks : Buddy.Prepare h.disk.arena.store h.disk.arena.pool x.free
  contents : BitmapPool.Lists x.bitmap x.free
  shards : ∃ bits, Shards.Matches x.privateSet { h.ledger with bits }
  tracker : Tracks x.user h.ledger.members

def allowed (x : State) (p : Nat) (site : Gates.Site) (fit : Bool) :=
  Gates.gate site (Shards.contains x.privateSet p) fit

def State.issued (x : State) (p : Nat) (b : BitmapOps.Grid) (xs : Pool)
    (t : Policy) : State :=
  { x with
    bitmap := b, free := xs, privateSet := Shards.insert x.privateSet p,
    user := t }

def State.freed (x : State) (p : Nat) (b : BitmapOps.Grid) (xs : Pool)
    (t : Policy) : State :=
  { x with
    bitmap := b, free := xs, privateSet := (Shards.remove x.privateSet p).2,
    user := t }

def State.queue (x : State) (p : Nat) (family : Family) : State :=
  { x with
    deferred := match family with | .data => x.deferred ++ [p] | .system => x.deferred
    metadata := match family with | .data => x.metadata | .system => x.metadata ++ [p] }

-- A successful call exposes the leaf-bit operations and the BTreeSet
-- effect. It need not supply a grant, membership or retirement proof.
-- The caller supplies byte extents and uses the correct page tracker.
-- A failed write before insert exposes no grant to a caller. Lost or
-- withdrawn free space can be discarded on the next bitmap walk.
inductive Call (c : Config) (h : Work) (x : State) :
    Work → State → Option Nat → Prop where
  | issue {b xs data t} (p : Nat) (raw : Blob)
      (hit : BitmapPool.Issue (x.arena h) x.bitmap p b xs)
      (size : Shape c.size p raw) (record : update data true p x.user = some t) :
      Call c h x (h.issue c p raw xs) (x.issued p b xs t) none
  | write (p : Nat) (raw : Blob) (site : Gates.Site) (fit : Bool)
      (edit : allowed x p site fit = some .edit)
      (size : capacity c.size p = raw.length) :
      Call c h x (h.write p raw) x (some p)
  | free {b xs data t} (p : Nat)
      (removed : (Shards.remove x.privateSet p).1 = true)
      (record : update data false p x.user = some t)
      (system : data = false → p ∉ entries x.user)
      (returned : BitmapPool.Release (x.arena h) x.bitmap p b xs) :
      Call c h x (h.free p) (x.freed p b xs t) (some p)
  | defer (p : Nat) (family : Family)
      (openTable : family = .data → x.user ≠ .closed)
      (removed : (Shards.remove x.privateSet p).1 = false) :
      Call c h x h (x.queue p family) none

inductive Run (c : Config) (h : Work) (x : State) : Work → State → Prop where
  | nil : Run c h x h x
  | step {i y j z p} (first : Run c h x i y) (op : Call c i y j z p) :
      Run c h x j z
  | disable {i y} (first : Run c h x i y) :
      Run c h x i { y with user := .ignore }

def Decisions (c : Config) (h : Work) (x : State) (id : Nat) :=
  (Shards.take x.privateSet).1.Perm h.ledger.members ∧
  (∀ result, reset x.user = some result ∨ close x.user = some result →
    result.1.Nodup ∧ ∀ p, p ∈ result.1 → p ∈ h.ledger.members) ∧
  ∀ p, h.ledger.uncommitted c.hash p = some (Shards.contains x.privateSet p) ∧
    h.ledger.retire p =
      some (if (Shards.remove x.privateSet p).1 then .freed else .deferred) ∧
    ∀ v, Image c.links h.disk v → ∀ site fit,
      let scope := c.scope id v
      allowed x p site fit = Gates.choose scope h.heap p site fit ∧
      (allowed x p site fit = some .edit → Cow.Exclusive scope h.heap p) ∧
      (Reach c.links h.disk.arena.store (seed v.root) p →
        allowed x p site fit = some (Gates.shared site) ∧
          (Shards.remove x.privateSet p).1 = false)

def Law :=
  ∀ c now id h x, Sound c now id h → Aligned c h x → Decisions c h x id ∧
    (∀ j y, Run c h x j y →
      Actions c none h j ∧ Effect c now id none h j ∧ Aligned c j y) ∧
    ∀ j y p, Call c h x j y p → Aligned c j y ∧
      (∀ irr, Action c irr h j) ∧
      ∀ g, (∀ n, p = some n → ¬g.frozen n) → Isolation.Cleanup c g h j []

end MVCC.MemoryOps
