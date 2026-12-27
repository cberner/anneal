-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Operations

namespace MVCC.Isolation
open Reclaim

-- Controller parameters are fixed for one sweep. Between callbacks
-- the system tree can release, allocate and write pages, including
-- reuse of the range freed by the previous callback.
structure Stage where
  window : Window
  source : Nat
  method : Method
  irreversible : Option Nat
  frozen : Roots

def Stage.requires (g : Stage) (v : View) :=
  Required g.irreversible v ∧
    (Protected g.window v ∨ v.family = .data ∧ v.id = g.source)

-- When restoring a savepoint, the table extraction and in-memory
-- split_off have removed later data records from this writer's scan.
-- At an ordinary commit or in the epilogue source is the latest id,
-- so this filter cannot remove any old record. Rows newly enqueued
-- under the open writer id cannot pass either pre-publication cutoff.
def survives (base : Nat) (a : Allocation) :=
  a.family = .data → ∀ k, a.retired = some k → k.id ≤ base

-- Private data-tree pages are handed off by flush_and_close. Only
-- system work remains until publication. The target restriction here
-- applies solely to those private pages. Protection of all committed
-- trees follows from the pin, allocation and ledger invariants.
inductive Service (c : Config) (g : Stage) (i : Work) : Work → List Nat → Prop where
  | allocate (p : Nat) (bs : Blob) (rest : Pool)
      (grant : Buddy.Grant i.disk.arena p rest) (shape : Pages.Shape c.size p bs) :
      Service c g i (i.issue c p bs rest) []
  | write (p : Nat) (bs : Blob) (admin : ¬g.frozen p)
      (test : i.ledger.uncommitted c.hash p = some true)
      (len : Pages.capacity c.size p = bs.length) : Service c g i (i.write p bs) []
  | free (p : Nat) (admin : ¬g.frozen p) (test : i.ledger.retire p = some .freed) :
      Service c g i (i.free p) []
  | adopt (p : Nat) (a : Allocation)
      (armed : g.irreversible = some g.window.durable)
      (entry : i.disk.journal p = some a) (post : a.post = true)
      (pending : g.window.durable < a.born) (current : a.retired = none) :
      Service c g i (i.adopt c p) []
  | release (p : Nat) (a : Allocation) (entry : i.disk.journal p = some a)
      (row : survives g.source a) (pick : Selected g.window g.method a) :
      Service c g i { i with disk := Reclaim.release i.disk p } [p]

-- Only extraction invokes the callback. Allocator work in the system
-- tree can free a private page without setting freed_any.
inductive Cleanup (c : Config) (g : Stage) (h : Work) : Work → List Nat → Prop where
  | nil : Cleanup c g h h []
  | snoc {i j xs ys} (before : Cleanup c g h i xs) (task : Service c g i j ys) :
      Cleanup c g h j (xs ++ ys)

structure Callbacks (g : Stage) (h j : Work) (xs : List Nat) : Prop where
  unique : xs.Nodup
  source : ∀ p, p ∈ xs → ∃ a, h.disk.journal p = some a ∧
    survives g.source a ∧ Selected g.window g.method a
  removed : ∀ p, p ∈ xs → j.disk.journal p = none
  retained : ∀ p a, j.disk.journal p = some a → h.disk.journal p = some a
  -- Private work, including adoption, cannot silently consume an old
  -- retirement. Only the corresponding extraction callback removes it.
  untouched : ∀ p a k, h.disk.journal p = some a → a.retired = some k →
    p ∉ xs → j.disk.journal p = some a

def Intact (g : Stage) (h j : Work) :=
  ∀ p, g.frozen p → p ∈ h.ledger.members →
    p ∈ j.ledger.members ∧ j.disk.arena.store p = h.disk.arena.store p

def Cleaned (c : Config) (g : Stage) (id : Nat) (h j : Work) :=
  Sound c g.window.latest id j ∧ Intact g h j ∧
  ∀ v, g.requires v → Image c.links h.disk v → Unchanged c.links h.disk j.disk v

def CleanupLaw :=
  (∀ w tx f (k : Key) rows, Ready w → w.latest < tx → k.id = tx →
    ¬eligible w ⟨.durable tx, rows⟩ f k ∧
    ¬eligible w ⟨.deferred tx, rows⟩ f k) ∧
  (∀ base (a : Allocation), a.WellFormed base → survives base a) ∧
  (∀ base k, trim base (some k) = some k ↔ k.id ≤ base) ∧
  ∀ c (g : Stage) id h j xs, Ready g.window → Sound c g.window.latest id h →
    Cleanup c g h j xs → Cleaned c g id h j ∧ Callbacks g h j xs

end MVCC.Isolation
