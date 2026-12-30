-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import NativeWitness
import ControllerPathProof
import Ids
import ReadClient
import ReaderOpenProof
import SchemaCallsProof
import WriterCodeProof
import CommitProof
import FinishProof
import PublicationProof
import WriterClient
import OutcomeProof
import WriterNativeProof
import EditCodeProof
import PathCodeProof
import CowClient
import HorizonCodeProof
import TableCodeProof
import QueueCodeProof
import DeferredQueueProof
import TrackingCodeProof
import SaveCodeProof
import RestoreCodeProof
import BuddyCodeProof
import HorizonProof
import BuddyProof
import AllocatorCallsProof
import MemoryOpsProof
import CutoffProof
import PageListProof
import QueueIndexProof
import CallbackProof
import ServiceReuse
import GuardDropProof
import NativePostProof
import RollbackOpsProof
import PhysicalDriverProof
import HeldGuardProof
import ReclaimClient
import QueryProof
import DelayedProof
import Exercise
import Compound
import SweepClient

namespace TxVerify
open MVCC

theorem reading : TxSpec.Reading :=
  ⟨selectors, ReadCode.code, Handles.code, Readers.law, Readers.Untyped.law,
   Readers.atomic, ReaderOpen.law, SchemaCalls.law⟩

theorem control : TxSpec.Control :=
  ⟨WriterCode.law, FinishCode.law, FlushCode.law, CommitCode.law,
    Publication.law, ReturnCode.law⟩

theorem copying : TxSpec.Copying :=
  ⟨⟨AllocationCode.law, OwnershipCode.law, EditCode.law, PathCode.law,
      MoveCode.law, Subtrees.law⟩,
    Cow.law, Gates.law, Cow.access, Moves.law, Cow.Directory.law, Cow.snapshots,
    Packing.law⟩

theorem sweeps : TxSpec.SweepCode :=
  ⟨HorizonCode.law, TableCode.law, QueueCode.law, TrackingCode.law, SaveCode.law,
    RestoreCode.law, BuddyCode.law, RepairCode.law⟩

theorem allocator : TxSpec.Allocator :=
  ⟨AllocatorCalls.law, BitmapOps.law, BitmapPool.law, Shards.law,
    PageTracking.law, MemoryOps.law, LivePins.law, Cutoff.law,
    PageListCodec.law, QueueIndex.law, Unpersisted.law, Callbacks.law,
    SweepPlan.law, NativeSweep.law, ServiceOps.law, GuardDrop.law,
    QueueStore.law, QueueJournal.law, NativePrepare.law, DirectDrain.law,
    NativePost.law, RollbackOps.law,
    NativeDispatch.law, RestoreRows.law, PhysicalDriver.law,
    HeldGuard.law⟩

open Isolation in
theorem histories : TxSpec.Histories TxProgram.program :=
  ⟨readLaw, invariant, operations, cleanupLaw, installLaw, exitLaw,
    historyLaw, isolationLaw, Gap.law, slotLaw, ByValue.law, Delayed.law, draftLaw,
    Driver.law increment, boundaryLaw increment⟩

theorem verify : Trusted.MirSemantics.UnitTheoremV2
    ⟨TxProgram.program, TxSpec.specs⟩ := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · decide
  · intro i b h
    cases i with
    | zero => injection h with he; subst he; exact make_ok.entry.safe
    | succ i =>
      cases i with
      | zero => injection h with he; subst he; exact raw_ok.entry.safe
      | succ i =>
        cases i with
        | zero => injection h with he; subst he; exact next_ok.entry.safe
        | succ _ => cases h
  · exact ⟨ids, reading, ⟨control, issues, Writers.law, Cancellation.law,
        Outcome.law, WriterNative.law⟩, copying,
      ⟨increment, sweeps, Reclaim.horizons, Buddy.law, Reclaim.law,
        Reclaim.publication, Reclaim.workLaw, Reclaim.handoff, Reclaim.DeferredQueue.law,
        Reclaim.trackerLaw, Reclaim.pinsLaw, Reclaim.viewLaw, allocator⟩, histories, Links.law,
      ControllerPath.law⟩

end TxVerify
