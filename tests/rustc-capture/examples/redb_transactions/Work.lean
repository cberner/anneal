-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Retirement
import FinishCode

namespace MVCC.Reclaim
open Pages

structure Config where
  size : Nat
  hash : Nat → Nat
  links : Links

structure Work where
  disk : Disk
  ledger : Ledger
  -- Original records of private pages claimed by the durable tail.
  -- Erasing on free prevents a later allocation of the same page
  -- number from inheriting the old retirement.
  adopted : Journal

def Work.heap (h : Work) : Heap := ⟨h.disk.arena.store, h.ledger⟩
def Work.start (d : Disk) (id : Nat) : Work := ⟨d, Ledger.empty id, fun _ => none⟩

def Config.scope (c : Config) (id : Nat) (v : View) : Scope :=
  ⟨id, c.size, c.hash, c.links, seed v.root⟩

structure Sound (c : Config) (now id : Nat) (h : Work) : Prop where
  inventory : Inventory c.size now h.disk
  privatePages : Private h.disk h.ledger
  epoch : h.ledger.epoch = id
  accurate : h.ledger.Accurate c.hash
  transferred : Adoptions now h.ledger h.adopted

def Work.issue (h : Work) (c : Config) (p : Nat) (bs : Blob) (pool : Pool) : Work :=
  ⟨{ h.disk with arena := Buddy.issue h.disk.arena p bs pool },
    h.ledger.insert c.hash p, h.adopted⟩

def Work.write (h : Work) (p : Nat) (bs : Blob) : Work :=
  ⟨{ h.disk with arena := Buddy.write h.disk.arena p bs }, h.ledger,
    h.adopted⟩

def Work.free (h : Work) (p : Nat) : Work :=
  ⟨{ h.disk with arena := Buddy.release h.disk.arena p },
    h.ledger.remove p, erase h.adopted p⟩

def Work.adopt (h : Work) (c : Config) (p : Nat) : Work :=
  ⟨{ h.disk with journal := erase h.disk.journal p }, h.ledger.insert c.hash p,
    fun q => if q = p then h.disk.journal p else h.adopted q⟩

-- The optional durable id permits adoption only during the irreversible
-- durable commit tail. No rollback or intervening writer can observe
-- those pages as committed system pages again. All user roots (including
-- the secondary) and both durable trees still require protection.
def Required (irreversible : Option Nat) (v : View) :=
  match irreversible with
  | none => True
  | some base => v.family = Family.data ∨ v.id ≤ base

-- A successful mutator service action. Ownership and freshness follow
-- from the tracker and the allocator, without reachability premises.
inductive Action (c : Config) (irr : Option Nat) (h : Work) : Work → Prop where
  | issue (p : Nat) (bs : Blob) (pool : Pool)
      (grant : Buddy.Grant h.disk.arena p pool) (shape : Shape c.size p bs) :
      Action c irr h (h.issue c p bs pool)
  | write (p : Nat) (bs : Blob)
      (test : h.ledger.uncommitted c.hash p = some true)
      (len : capacity c.size p = bs.length) : Action c irr h (h.write p bs)
  | free (p : Nat) (test : h.ledger.retire p = some .freed) :
      Action c irr h (h.free p)
  | defer (p : Nat) (test : h.ledger.retire p = some .deferred) : Action c irr h h
  | transfer (base p : Nat) (a : Allocation) (allowed : irr = some base)
      (entry : h.disk.journal p = some a) (fromPost : a.post = true)
      (claim : base < a.born) (openRow : a.retired = none) :
      Action c irr h (h.adopt c p)

inductive Actions (c : Config) (irr : Option Nat) (h : Work) : Work → Prop where
  | nil : Actions c irr h h
  | snoc {i j} (earlier : Actions c irr h i) (last : Action c irr i j) :
      Actions c irr h j

def Effect (c : Config) (now id : Nat) (irr : Option Nat) (h j : Work) :=
  Sound c now id j ∧ (irr = none → j.disk.journal = h.disk.journal) ∧
  ∀ v, Required irr v → Image c.links h.disk v →
    let scope := c.scope id v
    Cow.Run scope h.heap j.heap ∧ Cow.Safe scope j.heap ∧
      Unchanged c.links h.disk j.disk v

def undo : Work → List Nat → Work
  | h, [] => h
  | h, p :: ps => undo (h.free p) ps

-- reset can select just the current writer's data pages during a
-- restore. rollback_all takes the complete private ledger. Storage
-- errors before that point grant no reuse. A resize can withdraw free
-- blocks afterward via Prepare.shrink.
def RolledBack (c : Config) (now id : Nat) (h : Work) (xs : List Nat) :=
  let j := undo h xs
  Actions c none h j ∧ Effect c now id none h j ∧
    (∀ p, p ∈ j.ledger.members ↔ p ∈ h.ledger.members ∧ p ∉ xs) ∧
    ∀ p, p ∈ xs → j.disk.arena.store p = none ∧ page p ∈ j.disk.arena.pool ∧
      ∀ v, Image c.links h.disk v →
        Clear c.links (seed v.root) h.disk.arena.store p

def WorkLaw :=
  ∀ c now id h, Sound c now id h →
    (∀ v, Image c.links h.disk v → Cow.Safe (c.scope id v) h.heap) ∧
    (∀ irr j, Actions c irr h j → Effect c now id irr h j) ∧
    (∀ xs, xs.Nodup → (∀ p, p ∈ xs → p ∈ h.ledger.members) →
      RolledBack c now id h xs) ∧
    (FinishCode.drain h.ledger.members = some h.ledger.members ∧
      RolledBack c now id h h.ledger.members ∧
      (undo h h.ledger.members).ledger.members = []) ∧
    ∀ w m xs t, now = w.latest → Drain w m h.disk xs t →
      Sound c now id ⟨t, h.ledger, h.adopted⟩

end MVCC.Reclaim
