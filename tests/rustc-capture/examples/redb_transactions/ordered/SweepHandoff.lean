-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FlushCalls
import SweepLink

namespace MVCC.SweepHandoff
open Reclaim Isolation Driver Driver.Loops PublicMap
open GuardOps (State)

-- The same removal calls and allocator responses will service this
-- particular table invocation. There is no supplied cutoff record or
-- callback stack. Derive both from the returning machines.
structure Invocation where
  Tracker : Type
  Queue : Type
  Claim : Type
  Process : Type
  Worker : Type
  inner : SweepImage.Calls Tracker Queue Claim Process
  outer : SweepLink.Input Worker
  data : Batch
  system : Batch

def Invocation.stop (i : Invocation) (m : Durability) (site : SweepLink.Site) :=
  SweepLink.stop m i.data site

variable {M : Type}

structure Started (x : World M) (m : Durability) (s : ServiceOps.State)
    (tables : SweepImage.Tables) (site : SweepLink.Site) (i : Invocation) (b : Flush) :
    Prop where
  loaded : tables.Loaded x m
  plan : SweepPlan.both x.window x.db.clock m tables.data tables.system = some (i.data, i.system)
  valid : SweepLink.Site.Valid m i.data i.system site
  nested : SweepImage.Entered x m s (i.stop m site) tables i.inner
  caller : DeviceCall.Started (SweepLink.request x i.data i.system site m) i.outer
  table : b.present = QueueIndex.present tables.system
  ids : b.processed = WorkImage.removed i.inner.marks
  -- The allocator and the callback service must report the same
  -- pages in order. The existence and eligibility of those releases
  -- are conclusions, including when the table stops after a prefix.
  pages : ∀ out, SweepPlan.perform m s.pending
    (NativeSweep.before m i.data i.system (i.stop m site)) = some out →
      b.extracted = out.released

structure Returned (x : World M) (m : Durability) (s : ServiceOps.State)
    (tables : SweepImage.Tables) (site : SweepLink.Site) (i : Invocation) (b : Flush)
    (h : HorizonFrames.Stack) (p : Option ProcessFrames.Stack) : Prop where
  worker : SweepLink.Checked x m s tables i.data i.system site i.inner i.outer
  completed : ∃ out, SweepImage.Applied x m s (i.stop m site) tables i.inner
    i.data i.system out h p ∧ b.extracted = out.released
  stack : SweepRecords.Bound x m s (i.stop m site) b (tables.stack h p)
  seen : SweepRecords.Seen x m s (i.stop m site) b (tables.stack h p)
  marked : b.processed = WorkImage.removed i.inner.marks
  eligible : NativeSweep.Eligible x m b

def tables (a : FlushCalls.Input) : SweepImage.Tables :=
  ⟨a.sweep.source, a.sweep.data, a.sweep.system⟩

-- Ignore any old records in a.sweep. The provider supplies only
-- the table inputs. The newly built stack keeps those inputs, so
-- the durable worker must store exactly this set of vectors.
def attach (a : FlushCalls.Input) (h : HorizonFrames.Stack) (p : Option ProcessFrames.Stack) :=
  { a with sweep := (tables a).stack h p }

structure Closing (f : File) (x : State) (s : ServiceOps.State) (a : FlushCalls.Input)
    (m : Durability) (i : Invocation) : Prop where
  loaded : FlushPages.Loaded f (a.world x) a.prepared (a.binding.getD none) a.index
  clear : a.index.clear a.closed.alloc = true
  scan : Started (a.world x) m (NativePrepare.shut a.alloc s) (tables a) .complete i a.batch
  operations : SystemSplit.Operations (api f) (a.world x) a.prepared m a.batch
    (NativePrepare.shut a.alloc s) a.closed
  system : Lineage (api f).config.links (a.world x).now
    (a.batch.plan (a.world x) (.normal m)) a.service.finalWork.disk
    a.service.finalWork.ledger (systemView a.offered.version)
  rows : QueueJournal.Sent (a.world x) a.batch a.closed (.normal m)

def Complete (x : State) (s : ServiceOps.State) (a : FlushCalls.Input)
    (m : Durability) (i : Invocation) (h : HorizonFrames.Stack) (p : Option ProcessFrames.Stack) :=
  Returned (a.world x) m (NativePrepare.shut a.alloc s) (tables a) .complete i a.batch h p

def Law :=
  (∀ M (x : World M) m (s : ServiceOps.State) rows site i b,
    Unpersisted.Matches x.window.durable x.disk s.pending →
    Started x m s rows site i b → ∃ h p, Returned x m s rows site i b h p) ∧
  ∀ f x s (a : FlushCalls.Input) m,
    (a.SystemBatch f x s m → ∃ i, Closing f x s a m i) ∧
    ∀ i, PublicDriver.Ready f x s → a.User f x s → Closing f x s a m i →
      ∃ h p, Complete x s a m i h p ∧ (attach a h p).SystemBatch f x s m ∧
        Executed (a.world x) m a.batch

end MVCC.SweepHandoff
