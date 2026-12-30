-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OrderedTrees

namespace MVCC.MoveGrants
open Reclaim PublicMap TreeStorage TableBytes

abbrev Requests := Spec.Page → Option Spec.Page

def known (p : Spec.Page) :=
  decide (p.region < 1048576 ∧ p.order ≤ 20 ∧ p.stop ≤ 1048576)

def plan (x : MemoryOps.State) (requests : Requests) : Reloc.Plan :=
  ⟨requests, fun p => known p && Shards.contains x.privateSet (number p)⟩

-- The caller has reserved numbers, possibly for several tables.
-- Identify a reservation by its exact page number. The size, image,
-- membership in the ledger and full extent separation are conclusions.
structure Reserved (s : Store) (x : MemoryOps.State) (requests : Requests)
    (pages : List Spec.Page) : Prop where
  source : ∀ p q, requests p = some q → p.valid ∧ Live s (number p)
  target : ∀ p, p ∈ pages → ∀ q, requests p = some q →
    q.valid ∧ q.order = p.order ∧ Shards.contains x.privateSet (number q) = true ∧
    q ∉ pages
  distinct : ∀ p a, p ∈ pages → a ∈ pages → ∀ q, requests p = some q →
    requests a = some q → p = a

def Law := ∀ f now id h x requests r level tree,
  Sound (api f).config now id h → MemoryOps.Aligned (api f).config h x →
  Holds f.format h.disk.arena.store r level (some tree) →
  Reserved h.disk.arena.store x requests tree.pages →
  Reloc.Grants f.format (store h.disk.arena.store) (plan x requests) tree.pages ∧
    ∀ p, p.valid → ((plan x requests).uncommitted p = true ↔
      number p ∈ h.ledger.members)

end MVCC.MoveGrants
