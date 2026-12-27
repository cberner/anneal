-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Reclaim
import Ownership

namespace MVCC.Reclaim

-- The private draft has no effect on this journal until publication.
-- base is either the last local commit or the saved transaction from
-- the last successful restore. The system tree always rolls forward.
-- released lists the committed pages retired by the new edits.
-- part assigns pagination ids (irrelevant for in-memory data vectors).
structure Plan where
  id : Nat
  base : Nat
  released : Nat → Bool
  part : Nat → Nat
  owner : Nat → Family
  post : Bool
  adopted : Journal

def Plan.source (u : Plan) (now : Nat) : Family → Nat
  | .data => u.base
  | .system => now

def Plan.key (u : Plan) (p : Nat) : Key := ⟨u.id, u.part p⟩

def Plan.fresh (u : Plan) (p : Nat) : Allocation :=
  ⟨u.owner p, u.id, none, u.post⟩

def trim (base : Nat) : Option Key → Option Key
  | none => none
  | some k => if base < k.id then none else some k

-- A restore cancels DATA_FREED_TABLE rows after base. The memory
-- split_off is delayed to commit. All data allocations after base
-- (both allocation indexes) are then queued at the new epoch, so the
-- recorded retirement of a rolled-back page can move *later*.
def Plan.carry (u : Plan) (p : Nat) (a : Allocation) :=
  match a.family with
  | .system => a.retired
  | .data =>
    if u.base < a.born then some (u.key p) else trim u.base a.retired

def Plan.update (u : Plan) (p : Nat) (a : Allocation) : Allocation :=
  { a with retired := if u.released p then some (u.key p) else u.carry p a }

-- System edits before the irreversible tail can already have queued
-- an epilogue page. Adoption later inserts it into the physical ledger,
-- but publication must keep its original birth and its retirement row.
def Plan.member (u : Plan) (p : Nat) :=
  if u.released p then (u.adopted p).map (u.update p) else some (u.fresh p)

def Plan.install (u : Plan) (d : Disk) (l : Ledger) : Disk :=
  ⟨d.arena, fun p => if l.members.contains p then u.member p
    else (d.journal p).map (u.update p)⟩

-- Private ownership includes pages transferred to the writer. The
-- ghost adoption map is disjoint from the public journal.
def Private (d : Disk) (l : Ledger) :=
  ∀ p, p ∈ l.members → Live d.arena.store p ∧ d.journal p = none

def Adoptions (now : Nat) (l : Ledger) (adopted : Journal) :=
  ∀ p a, adopted p = some a → p ∈ l.members ∧ a.WellFormed now ∧
    a.post = true ∧ a.retired = none

def Plan.retires (u : Plan) (now : Nat) (d : Disk) (p : Nat) :=
  (∃ a, d.journal p = some a ∧ a.spans a.family (u.source now a.family)) ∨
    (u.post = false ∧ u.owner p = .system ∧ ∃ a, u.adopted p = some a)

structure Issuable (now : Nat) (u : Plan) (d : Disk) (l : Ledger) : Prop where
  newer : now < u.id
  fromPast : u.base ≤ now
  epoch : l.epoch = u.id
  privatePages : Private d l
  transferred : Adoptions now l u.adopted
  -- The M3 tree retirement list is duplicate-free and retires only
  -- pages of the source tree. The two tree families are disjoint.
  retires : ∀ p, u.released p = true → u.retires now d p
  epilogue : u.post = true → ∀ p, p ∈ l.members → u.owner p = .system

-- M3 lineage for the output of a tree edit, relocation or restore.
-- A reachable page is either freshly supplied by this writer or
-- retained from the input and absent from the edit's retirement list.
-- Only the input epoch matters here. No post-publication allocation
-- or reader-safety predicate is required of the tree operation.
def Lineage (links : Links) (now : Nat) (u : Plan) (d : Disk) (l : Ledger)
    (v : View) :=
  v.id = u.id ∧
  ∀ p, Reach links d.arena.store (seed v.root) p →
    (p ∈ l.members ∧ u.owner p = v.family ∧ u.released p = false) ∨
    (u.released p = false ∧ ∃ a, d.journal p = some a ∧
      a.spans v.family (u.source now v.family))

-- A useful form of the lineage obligation when the input tree is
-- still intact. Its allocation facts will follow from its Image.
def Inherits (links : Links) (now : Nat) (u : Plan) (d : Disk) (l : Ledger)
    (src out : View) :=
  src.family = out.family ∧ src.id = u.source now out.family ∧
  out.id = u.id ∧ ∀ p, Reach links d.arena.store (seed out.root) p →
    (p ∈ l.members ∧ u.owner p = out.family ∧ u.released p = false) ∨
      (u.released p = false ∧ Reach links d.arena.store (seed src.root) p)

def Published (size now : Nat) (u : Plan) (d : Disk) (l : Ledger) :=
  let t := u.install d l
  Inventory size u.id t ∧
  (∀ links v, v.id ≤ now → Image links d v → Image links t v) ∧
  (∀ links v, Lineage links now u d l v → Image links t v) ∧
  (∀ links src out, Image links d src → Inherits links now u d l src out →
    Lineage links now u d l out) ∧
  (∀ p, p ∈ l.members → u.released p = false → t.journal p = some (u.fresh p)) ∧
  (∀ p, u.released p = true → ∃ a,
    (d.journal p = some a ∨ (u.adopted p = some a ∧ p ∈ l.members ∧
      a.post = true ∧ a.family = .system)) ∧ u.carry p a = none ∧
    t.journal p = some (u.update p a) ∧
    (u.update p a).retired = some (u.key p)) ∧
  ∀ p a, d.journal p = some a →
    t.journal p = some (u.update p a) ∧
    (u.released p = true → (u.update p a).retired = some (u.key p)) ∧
    (a.family = .data → u.base < a.born →
      (u.update p a).retired = some (u.key p)) ∧
    (a.family = .data → a.born ≤ u.base → u.released p = false →
      (u.update p a).retired = trim u.base a.retired) ∧
    (a.family = .system → u.released p = false →
      (u.update p a).retired = a.retired)

-- The allocation log purges keys strictly below the horizon. A page
-- retired at or before the purge epoch was allocated strictly before
-- it. Its allocation entry cannot survive an epilogue release.
def Purged :=
  ∀ w scan a purge, Ready w → a.WellFormed w.latest →
    scan.phase = .after purge → w.latest < sentinel →
    Selected w (.queued scan) a → a.born < purge

def PublicationLaw :=
  Purged ∧ ∀ size now u d l, Inventory size now d → Issuable now u d l →
    Published size now u d l

end MVCC.Reclaim
