-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DraftPages
import SweepRecords
import SystemSplit

namespace MVCC.FlushPages
open Reclaim Isolation PublicMap TreeStorage
open GuardOps (State)

-- Crossing to a different table or following a schema-specific
-- extension leaves the two trees tracked by the selected operations.
-- Branch children and the selected descriptor never require this case.
inductive Other (f : File) (s : Store) (r table : Root) : Role → Nat → Prop where
  | extra {i p raw k q} (fromRoot : Visit (api f).config.links s (seed r) i p)
      (atPage : s p = some raw) (edge : f.extra i p raw k q) :
      Other f s r table k q
  | sibling {p raw q} (fromRoot : Visit (api f).config.links s (seed r) 0 p)
      (atPage : s p = some raw) (edge : leafTo f.format raw q)
      (different : ¬seed table q) : Other f s r table 1 q
  | child {i p raw k q} (parent : Other f s r table i p)
      (atPage : s p = some raw) (edge : (api f).config.links i p raw k q) :
      Other f s r table k q

def User (f : File) (x : State) (w : Draft Rows) :=
  Reach (api f).config.links x.store (seed w.version.user.root)

-- Redb reserves relocation destinations with PageTracker::ignore().
-- Read the data family from the final trees, independently of the
-- optional tracker. The foreign service enumerates the other schemas.
structure Index where
  directory : Option Spec.View
  selected : Option Spec.View
  foreign : List Nat

def Index.pages (i : Index) :=
  ((PageScope.pages i.directory ++ PageScope.pages i.selected).map TableBytes.number) ++
    i.foreign

def Index.label (i : Index) (b : Flush) : Flush :=
  { b with owner := fun p => if i.pages.contains p then .data else b.owner p }

-- Check both actual retirement queues. A restore may also requeue
-- pages in alloc.restored, which are not new retirements.
def Index.clear (i : Index) (t : MemoryOps.State) :=
  (t.deferred ++ t.metadata).all fun p => !(i.pages.contains p)

structure Loaded (f : File) (x : State) (w : Draft Rows) (table : Root) (i : Index) : Prop where
  directory : ∃ h, Holds f.format x.store w.version.user.root h i.directory
  selected : ∃ h, Holds f.format x.store table h i.selected
  other : ∀ k p, Other f x.store w.version.user.root table k p →
    p ∈ i.foreign ∧ (p ∈ x.work.ledger.members ∨
      Reach (api f).config.links x.store (seed x.source.root) p)

structure Batch (f : File) (x : State) (w : Draft Rows) (s : ServiceOps.State)
    (table : Root) (m : Durability) (i : Index) (raw : Flush) (out : ServiceOps.State)
    (log : SweepRecords.Stack) : Prop where
  loaded : Loaded f x w table i
  clear : i.clear out.alloc = true
  scan : SweepRecords.Bound x m s none (i.label raw) log
  operations : SystemSplit.Operations (api f) x w m (i.label raw) s out
  system : Lineage (api f).config.links x.now ((i.label raw).plan x (.normal m)) raw.finalWork.disk
    raw.finalWork.ledger (systemView (raw.close w).version)
  rows : QueueJournal.Sent x (i.label raw) out (.normal m)

def Law :=
  ∀ f x w table i, Loaded f x w table i →
    (∀ p, User f x w p →
      (DraftPages.On f x.work w.version.user.root p ∨ DraftPages.On f x.work table p ∨
        ∃ k, Other f x.store w.version.user.root table k p) ∧
      p ∈ i.pages ∧ (∀ b, (i.label b).owner p = .data) ∧
      ∀ t, i.clear t = true → p ∉ t.deferred ∧ p ∉ t.metadata) ∧
    ∀ s m raw out log, Batch f x w s table m i raw out log →
      (∀ p, raw.released p = true ↔ p ∈ out.alloc.deferred ∨ p ∈ out.alloc.metadata) ∧
      (DraftPages.Paths f x.source.root x.work w.version.user.root table →
        NativeDispatch.Full (api f) x w s m (i.label raw) out)

end MVCC.FlushPages
