-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Pages

namespace MVCC

-- All clones of the writer's allocator operate on this same set. Use
-- any enumeration of the union of the shards. Sharding is a deterministic
-- function of the page number, as is the bit index. Set operations have
-- the usual finite-set contract. Track conservative filter bits separately.
-- A hit need not imply membership. Draining preserves the bits. A later
-- epoch may start with arbitrary stale hits from an earlier one.
structure Ledger where
  epoch : Nat
  members : List Nat
  bits : Nat → Bool

structure Heap where
  store : Store
  ledger : Ledger

structure Scope where
  epoch : Nat
  size : Nat
  hash : Nat → Nat
  links : Links
  roots : Roots

namespace Ledger
open Flow

def empty (epoch : Nat) : Ledger := ⟨epoch, [], fun _ => false⟩

def insert (l : Ledger) (hash : Nat → Nat) (p : Nat) : Ledger :=
  ⟨l.epoch, p :: l.members, fun k => if k = hash p then true else l.bits k⟩

def remove (l : Ledger) (p : Nat) : Ledger :=
  { l with members := l.members.filter fun q => q != p }

def drain (l : Ledger) : Ledger := { l with members := [] }

def Accurate (l : Ledger) (hash : Nat → Nat) :=
  l.members.Nodup ∧ ∀ p, p ∈ l.members → l.bits (hash p) = true

-- Follow the bit test in contains and interpret the value returned
-- through PageAllocator::uncommitted. Only the second path consults
-- the exact set. OwnershipCode checks the arguments and memory orders.
def uncommitted (l : Ledger) (hash : Nat → Nat) (p : Nat) :=
  let miss := Slots.bit (!l.bits (hash p))
  match (trace AllocationMir.uncommitted []).bind List.getLast?,
        (trace OwnershipMir.contains [miss]).bind List.getLast? with
  | some (.returned (.result 1)), some (.returned (.lit 0)) => some false
  | some (.returned (.result 1)), some (.returned (.result 9)) =>
    some (l.members.contains p)
  | _, _ => none

inductive Fate where
  | freed
  | deferred

-- The branch here is on remove's return value, independently of the
-- Bloom filter. Require the memory free or the actual push of this page.
def retire (l : Ledger) (p : Nat) : Option Fate :=
  let removed := Slots.bit (l.members.contains p)
  match events AllocationMir.freeOwned [removed] [4] with
  | some [.call 4 _ [.result 3, .input 2, .input 3], .returned (.lit 1)] =>
    match events AllocationMir.conditional [1] [3] with
    | some [.returned _] => some .freed
    | _ => none
  | some [.returned (.lit 0)] =>
    match events AllocationMir.conditional [0] [3] with
    | some [.call 3 _ [.input 4, .input 2], .returned _] => some .deferred
    | _ => none
  | _ => none

end Ledger
namespace Cow
open Pages

def begin (c : Scope) (s : Store) : Heap := ⟨s, Ledger.empty c.epoch⟩

structure Safe (c : Scope) (h : Heap) : Prop where
  physical : Physical c.size h.store
  covered : Covered c.links h.store c.roots
  epoch : h.ledger.epoch = c.epoch
  accurate : h.ledger.Accurate c.hash
  privatePages : ∀ p, p ∈ h.ledger.members →
    Live h.store p ∧ ¬Reach c.links h.store c.roots p

def Own (c : Scope) (h : Heap) (p : Nat) :=
  h.ledger.uncommitted c.hash p = some true

def Exclusive (c : Scope) (h : Heap) (p : Nat) :=
  h.ledger.epoch = c.epoch ∧ p ∈ h.ledger.members ∧ Live h.store p ∧
    Clear c.links c.roots h.store p ∧
    ∀ q, Live h.store q → q ≠ p → Separate p q

def reserve (c : Scope) (h : Heap) (p : Nat) (raw : Blob) : Heap :=
  ⟨put h.store p (some raw), h.ledger.insert c.hash p⟩

def overwrite (h : Heap) (p : Nat) (raw : Blob) : Heap :=
  ⟨put h.store p (some raw), h.ledger⟩

def release (h : Heap) (p : Nat) : Heap :=
  ⟨put h.store p none, h.ledger.remove p⟩

def adopt (c : Scope) (h : Heap) (p : Nat) : Heap :=
  ⟨h.store, h.ledger.insert c.hash p⟩

def drained (h : Heap) : Heap := ⟨h.store, h.ledger.drain⟩

-- The free-space protocol supplies Fresh for either allocation policy.
-- It also justifies an irreversible transfer of unpersisted metadata.
-- No adopted page may belong to the protected graph. Reclamation of
-- committed pages needs a separate cutoff proof. Deferral alone grants
-- no authority to release them. A failed call with no effect stutters.
inductive Step (c : Scope) (h : Heap) : Heap → Prop where
  | allocate (p : Nat) (raw : Blob) (space : Fresh h.store p)
      (shape : Shape c.size p raw) : Step c h (reserve c h p raw)
  | write (p : Nat) (raw : Blob) (test : Own c h p)
      (sized : capacity c.size p = raw.length) :
      Step c h (overwrite h p raw)
  | free (p : Nat) (test : h.ledger.retire p = some .freed) :
      Step c h (release h p)
  | defer (p : Nat) (test : h.ledger.retire p = some .deferred) : Step c h h
  | transfer (p : Nat) (present : Live h.store p) (new : p ∉ h.ledger.members)
      (system : ¬Reach c.links h.store c.roots p) : Step c h (adopt c h p)
  | drain : Step c h (drained h)

inductive Run (c : Scope) (h : Heap) : Heap → Prop where
  | nil : Run c h h
  | snoc {i j} (earlier : Run c h i) (last : Step c i j) : Run c h j

def Permission (c : Scope) (h : Heap) :=
  Grants h.store ∧ ∀ p,
    (Own c h p ↔ p ∈ h.ledger.members) ∧
    (Own c h p → Exclusive c h p) ∧
    (h.ledger.retire p = some .freed ↔ Own c h p) ∧
    (Reach c.links h.store c.roots p →
      h.ledger.uncommitted c.hash p = some false ∧
      h.ledger.retire p = some .deferred)

def Law :=
  (∀ c s, Physical c.size s → Covered c.links s c.roots →
    Safe c (begin c s)) ∧
  ∀ c h, Safe c h → Permission c h ∧
    ∀ j, Run c h j → Safe c j ∧ Preserves c.links c.roots h.store j.store

end Cow
end MVCC
