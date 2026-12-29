-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- anneal-assumes a single ExclusiveWriter database without reentry or recovery.
-- anneal-assumes valid Rust moves, retags and lifetimes on observed paths.
-- anneal-assumes normal primitive calls, no overflow and no failed assertions.
-- anneal-assumes coherent whole-page I/O and the supplied storage replies.
-- anneal-assumes faithful Arc, Mutex, collection and dynamic dispatch effects.
-- anneal-assumes the caller's primitive frames on each executed MIR step.
-- anneal-assumes normalized page numbers and the initial free bitmap geometry.
-- anneal-assumes tree calls report the actual bytes and page lineage.

prelude
import Trusted.MirSemantics
import NativeLinks
import ControllerPath
import ReaderOpen
import Outcome
import WriterNative
import Directory
import Packing
import RestoreCode
import Buddy
import MemoryOps
import Cutoff
import QueueIndex
import Callbacks
import SweepPlan
import NativeSweep
import ServiceOps
import GuardDrop
import QueueStore
import QueueJournal
import NativePrepare
import DirectDrain
import NativePost
import RollbackOps
import NativeDispatch
import RestoreRows
import PhysicalDriver
import HeldGuard
import AllocatorView
import DeferredQueue
import Delayed
import Driver
import Gap

namespace Spec
open Trusted.MirAst Trusted.MirSemantics

def val (n : Nat) : Val := .scalar ⟨.i64, false, BitVec.ofNat 128 n⟩

def succ (q : Query) : Option TerminalOut :=
  match q.args with
  | [.tuple [.scalar n]] =>
    if n.bits.toNat + 1 < 18446744073709551616 then
      some (.returned ⟨.tuple [val (n.bits.toNat + 1)], q.callerMem⟩)
    else some (.aborted q.callerMem)
  | _ => none

def exactResult (p : Program) (id : DefId) (name : String)
    (model : Query → Option TerminalOut) : Prop :=
  ∃ b, Trusted.MirSemantics.getElem? p.bodies id = some b ∧ b.identity = name ∧
  ∀ q, ValidEntryArgsV2 b q →
    ∃ out, model q = some out ∧ BehaviorV2 (entryProgForBody p id) q out ∧
      ¬ DivergesV2 (entryProgForBody p id) q ∧
      SatisfiesPostV2 (entryProgForBody p id) q (fun o => o = out)

def make (q : Query) : Option TerminalOut :=
  match q.args with
  | [x] => some (.returned ⟨.tuple [x], q.callerMem⟩)
  | _ => none

def raw (q : Query) : Option TerminalOut :=
  match q.args with
  | [.tuple [x]] => some (.returned ⟨x, q.callerMem⟩)
  | _ => none

def Ids (p : Program) : Prop :=
  p.pointerWidthBits = 64 ∧
    exactResult p 0 "rust-path-v1::transaction_tracker::TransactionId::new" make ∧
    exactResult p 1 "rust-path-v1::transaction_tracker::TransactionId::raw_id" raw ∧
    exactResult p 2 "rust-path-v1::transaction_tracker::TransactionId::next" succ

def Reading :=
  MVCC.Slots.Law SlotMir.program ∧ MVCC.ReadCode.Law ∧
    MVCC.Handles.Law ∧ MVCC.Readers.Law ∧ MVCC.Readers.Untyped.Law ∧
    MVCC.Readers.Output.Atomic ∧ MVCC.ReaderOpen.Law

def Control :=
  MVCC.WriterCode.Law ∧ MVCC.FinishCode.Law ∧ MVCC.FlushCode.Law ∧
    MVCC.CommitCode.Law ∧ MVCC.Publication.Law ∧ MVCC.ReturnCode.Law

-- The input at issue_write_transaction_id is the maximum of the
-- tracker's counter and the latest local id. The epilogue calls next
-- on the live writer id. Check both uses against the native entry.
def Increments (p : Program) (n result : Nat) :=
  BehaviorV2 (entryProgForBody p 2)
    ⟨[.tuple [val n]], ⟨[]⟩⟩ (.returned ⟨.tuple [val result], ⟨[]⟩⟩)

def Issues (p : Program) :=
  ∀ (Map : Type) (db : MVCC.Database Map),
    (MVCC.fits (MVCC.fresh db) →
      Increments p (max db.clock (MVCC.latest db.header).user.id)
        (MVCC.Writers.start db).version.user.id) ∧
    ∀ (v : MVCC.Version Map) (root : MVCC.Root), MVCC.fits (v.user.id + 1) →
      Increments p v.user.id (MVCC.Writers.extra v root).user.id

def Writing (p : Program) :=
  Control ∧ Issues p ∧ MVCC.Writers.Law ∧ MVCC.Cancellation.Law ∧
    MVCC.Outcome.Law ∧ MVCC.WriterNative.Law

def Mutators :=
  MVCC.AllocationCode.Law ∧ MVCC.OwnershipCode.Law ∧
  MVCC.EditCode.Law ∧ MVCC.PathCode.Law ∧ MVCC.MoveCode.Law ∧
  MVCC.Subtrees.Law

def Copying :=
  Mutators ∧ MVCC.Cow.Law ∧ MVCC.Gates.Law ∧ MVCC.Cow.Access ∧
  MVCC.Moves.Law ∧ MVCC.Cow.Directory.Law ∧ MVCC.Cow.Snapshots ∧
  MVCC.Packing.Law

def SweepCode :=
  MVCC.HorizonCode.Law ∧ MVCC.TableCode.Law ∧ MVCC.QueueCode.Law ∧
    MVCC.TrackingCode.Law ∧ MVCC.SaveCode.Law ∧ MVCC.RestoreCode.Law ∧
    MVCC.BuddyCode.Law ∧ MVCC.RepairCode.Law

def Allocator :=
  MVCC.AllocatorCalls.Law ∧ MVCC.BitmapOps.Law ∧ MVCC.BitmapPool.Law ∧
    MVCC.Shards.Law ∧ MVCC.PageTracking.Law ∧ MVCC.MemoryOps.Law ∧
    MVCC.LivePins.Law ∧ MVCC.Cutoff.Law ∧ MVCC.PageListCodec.Law ∧
    MVCC.QueueIndex.Law ∧ MVCC.Unpersisted.Law ∧ MVCC.Callbacks.Law ∧
    MVCC.SweepPlan.Law ∧ MVCC.NativeSweep.Law ∧ MVCC.ServiceOps.Law ∧
    MVCC.GuardDrop.Law ∧
    MVCC.QueueStore.Law ∧ MVCC.QueueJournal.Law ∧ MVCC.NativePrepare.Law ∧
    MVCC.DirectDrain.Law ∧ MVCC.NativePost.Law ∧ MVCC.RollbackOps.Law ∧
    MVCC.NativeDispatch.Law ∧ MVCC.RestoreRows.Law ∧
    MVCC.PhysicalDriver.Law ∧
    MVCC.HeldGuard.Law

def Reclamation (p : Program) :=
  (∀ n, MVCC.fits (n + 1) → Increments p n (n + 1)) ∧
  SweepCode ∧ MVCC.Reclaim.Laws ∧ MVCC.Buddy.Law ∧
    MVCC.Reclaim.Law ∧ MVCC.Reclaim.PublicationLaw ∧ MVCC.Reclaim.WorkLaw ∧
    MVCC.Reclaim.HandoffLaw ∧ MVCC.Reclaim.DeferredQueue.Law ∧
    MVCC.Reclaim.TrackerLaw ∧ MVCC.Reclaim.PinsLaw ∧ MVCC.Reclaim.ViewLaw ∧
    Allocator

def Histories (p : Program) :=
  MVCC.Isolation.ReadLaw ∧ MVCC.Isolation.Invariant ∧
    MVCC.Isolation.Operations ∧ MVCC.Isolation.CleanupLaw ∧
    MVCC.Isolation.InstallLaw ∧ MVCC.Isolation.ExitLaw ∧
    MVCC.Isolation.HistoryLaw ∧ MVCC.Isolation.IsolationLaw ∧
    MVCC.Isolation.Gap.Law ∧ MVCC.Isolation.SlotLaw ∧
    MVCC.Isolation.ByValue.Law ∧ MVCC.Isolation.Delayed.Law ∧
    MVCC.Isolation.DraftLaw ∧ MVCC.Isolation.Driver.Law (Increments p) ∧
    MVCC.Isolation.BoundaryLaw (Increments p)

def specs : SpecsV2 := {
  property := fun p => Ids p ∧ Reading ∧ Writing p ∧ Copying ∧ Reclamation p ∧ Histories p ∧
    Links.Law ∧ ControllerPath.Law
}

end Spec
