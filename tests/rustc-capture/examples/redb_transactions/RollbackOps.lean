-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import NativePrepare
import WriterAbort
import Dispatch

namespace MVCC.RollbackOps
open Reclaim MemoryOps FileSpace

-- A restore removes individual pages. On rollback_all the real set
-- is taken before iteration. In that case privateSet below denotes the
-- remaining elements of the detached set. No allocation or membership
-- probe can interleave with its destruction.
inductive Free : Work → State → List Nat → State → Prop where
  | nil {h x} : Free h x [] x
  | cons {h x p bits pool ps y}
      (release : BitmapPool.Give x.bitmap (Pages.page p) bits)
      (listed : BitmapPool.Contents bits pool)
      (rest : Free (h.free p) (x.freed p bits pool x.user) ps y) :
      Free h x (p :: ps) y

def Restore (h : Work) (x : State) (pages : List Nat) (y : State) :=
  ∃ set policy z, PageTracking.reset x.user = some (set, policy) ∧ pages.Perm set ∧
    Free h { x with user := policy } pages z ∧ y = { z with restored := [], deferred := [] }

def contains (p : M1.Page) (r i : Nat) :=
  p.region = r ∧ p.start ≤ i ∧ i < p.stop

def returned (x : State) (ps : List Nat) (r i : Nat) :=
  unused x.free r i ∨ ∃ n, n ∈ ps ∧ contains (Pages.page n) r i

-- Distinguish storage failure before the drain, successful shrink,
-- and a complete drain with no change of layout. Even a failed resize
-- must account for every released position.
def Space (r : Cancellation.Input) (d : Disk) (x : State) (ps : List Nat) (y : State) :=
  if r.io then y.bitmap = x.bitmap ∧ y.free = x.free
  else match r.resize with
    | some false => Prefix d (returned x ps) y.free
    | _ => ∀ region i, unused y.free region i ↔ returned x ps region i

-- rollback_growth calls storage.resize before touching the allocator
-- or layout. The error edge and the no-growth path both leave the
-- bitmap and free list exactly as they were after rollback_all.
def Adjust (r : Cancellation.Input) (d : Disk) (x y : State) :=
  match r.resize with
  | some false => Trim d x y
  | none | some true => y.bitmap = x.bitmap ∧ y.free = x.free

def discard (x : State) : State :=
  ⟨x.bitmap, x.free, Shards.empty, .ignore, [], [], []⟩

-- Both the full take and the page traversal can enumerate the set
-- in a different order from insertion. Preserve the order seen by
-- the rollback loop, including the no-drain I/O error case.
def Unwind (h : Work) (x : State) (r : Cancellation.Input)
    (order : List Nat) (y : State) :=
  order.Perm (Shards.take x.privateSet).1 ∧
    if r.io then y = discard x
    else ∃ z, Free h { x with user := .ignore } order z ∧
      Adjust r (undo h order).disk z y ∧ y = discard y

def result (h : Work) (r : Cancellation.Input) :=
  match r.expected with
  | .cancel _ how => Isolation.rollback h how
  | _ => h.disk

def Law :=
  ∀ c now id h x, Sound c now id h → Aligned c h x →
    (∀ ps y, Restore h x ps y →
      ps.Nodup ∧ (∀ p, p ∈ ps → p ∈ h.ledger.members) ∧
      RolledBack c now id h ps ∧ Aligned c (undo h ps) y ∧
      ∀ g j, unused y.free g j ↔ returned x ps g j) ∧
    ∀ r order y, Unwind h x r order y →
      order.Perm h.ledger.members ∧
      (∀ leak old created, WriterAbort.run leak old created order r =
        some (WriterAbort.after old created order r)) ∧
      Aligned c (Work.start (result h r) id) y ∧
      Space r (undo h order).disk x order y ∧
      (r.io = true → result h r = h.disk) ∧
      (r.io = false → ∀ p, p ∈ order → (result h r).arena.store p = none)

end MVCC.RollbackOps
