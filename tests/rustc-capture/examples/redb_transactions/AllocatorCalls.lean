-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterCalls

namespace MVCC.AllocatorCalls
open MirView (Calls Supplies)

-- These are the callee identities for the steps below. They also
-- cover both allocation policies, both extraction passes and the
-- separate tracking of data allocations for savepoints. Each check
-- compares the instantiated FnDef and argument count as well as the
-- method path. The controller traces check arguments and results.
open MirEvidenceAllocationMir in
def Private :=
  Calls body_writeAccess 7 MirEvidenceOwnershipMir.body_address ∧
  Calls body_claim 3 MirEvidenceUnpersistedMir.body_take ∧
  Calls body_freshAllocator 0 MirEvidenceOwnershipMir.body_newSet ∧
  Calls body_uncommitted 1 MirEvidenceOwnershipMir.body_contains ∧
  Calls body_allocate 4 MirEvidenceBuddyMir.body_allocate ∧
  Calls body_allocate 10 MirEvidenceBuddyMir.body_lowest ∧
  Calls body_allocate 18 MirEvidenceOwnershipMir.body_record ∧
  Calls body_lowest 1 MirEvidenceBuddyMir.body_lowest ∧
  Calls body_lowest 9 MirEvidenceOwnershipMir.body_record ∧
  Calls body_free 1 MirEvidenceOwnershipMir.body_forget ∧
  Calls body_free 3 MirEvidenceBuddyMir.body_release ∧
  Calls body_freeOwned 1 MirEvidenceOwnershipMir.body_forget ∧
  Calls body_freeOwned 4 MirEvidenceBuddyMir.body_release ∧
  Calls body_conditional 0 body_freeOwned ∧
  Calls body_adopt 7 body_claim ∧
  Calls body_adopt 11 MirEvidenceOwnershipMir.body_record ∧
  Calls body_mutable 1 body_writeAccess ∧
  Calls MirEvidenceDraftMir.body_mark 2 MirEvidenceDraftMir.body_any ∧
  Calls MirEvidenceDraftMir.body_mark 6 MirEvidenceDraftMir.body_disable ∧
  Calls MirEvidenceOwnershipMir.body_record 0
    MirEvidenceOwnershipMir.body_flag ∧
  Calls MirEvidenceOwnershipMir.body_record 8
    MirEvidenceOwnershipMir.body_shard ∧
  Calls MirEvidenceOwnershipMir.body_forget 0
    MirEvidenceOwnershipMir.body_shard ∧
  Calls MirEvidenceOwnershipMir.body_contains 0
    MirEvidenceOwnershipMir.body_flag ∧
  Calls MirEvidenceOwnershipMir.body_contains 5
    MirEvidenceOwnershipMir.body_shard ∧
  Calls MirEvidenceOwnershipMir.body_address 1
    MirEvidenceOwnershipMir.body_pageSize ∧
  Calls MirEvidenceOwnershipMir.body_address 13
    MirEvidenceOwnershipMir.body_pageSize ∧
  Calls MirEvidenceStageMir.body_dirty 0 body_uncommitted

open MirEvidenceBuddyMir in
def Reserve :=
  Calls body_takeBit 0 MirEvidenceBitmapMir.body_findBit ∧
  Calls body_takeBit 4 MirEvidenceBitmapMir.body_setBit ∧
  Calls body_allocate 0 body_allocateHelper ∧
  Calls body_allocate 3 body_track ∧
  Calls body_lowest 0 body_allocateHelper ∧
  Calls body_lowest 3 body_track ∧
  Calls body_allocateHelper 2 body_ceil ∧
  Calls body_allocateHelper 6 body_retry ∧
  Calls body_allocateHelper 20 body_retry ∧
  Calls body_allocateHelper 27 MirEvidenceOwnershipMir.body_address ∧
  Calls body_retry 2 body_find ∧
  Calls body_retry 7 body_findLow ∧
  Calls body_retry 9 body_alloc ∧
  Calls body_retry 12 body_number ∧
  Calls body_alloc 0 body_take ∧
  Calls body_take 2 MirEvidenceBitmapMir.body_orderBits ∧
  Calls body_take 3 body_takeBit ∧
  Calls body_take 7 body_take ∧
  Calls body_take 16 MirEvidenceBitmapMir.body_orderBits ∧
  Calls body_take 18 MirEvidenceBitmapMir.body_readBit ∧
  Calls body_take 24 MirEvidenceBitmapMir.body_readBit ∧
  Calls body_take 29 MirEvidenceBitmapMir.body_clearBit ∧
  Calls body_findLow 0 body_take ∧
  Calls body_findLow 12 body_take ∧
  Calls body_findLow 17 body_give ∧
  Calls body_findLow 19 body_give ∧
  Calls body_findLow 30 MirEvidenceBitmapMir.body_orderBits ∧
  Calls body_findLow 32 MirEvidenceBitmapMir.body_readBit ∧
  Calls body_findLow 38 MirEvidenceBitmapMir.body_readBit ∧
  Calls body_findLow 43 MirEvidenceBitmapMir.body_clearBit ∧
  Calls body_find 1 MirEvidenceBitmapMir.body_findBit

open MirEvidenceBuddyMir in
def Recycle :=
  Calls body_release 0 body_releaseHelper ∧
  Calls body_releaseHelper 0 body_untrack ∧
  Calls body_releaseHelper 5 body_free ∧
  Calls body_releaseHelper 8 body_mark ∧
  Calls body_releaseHelper 10 MirEvidenceOwnershipMir.body_address ∧
  Calls body_free 1 MirEvidenceBitmapMir.body_orderBits ∧
  Calls body_free 2 MirEvidenceBitmapMir.body_readBit ∧
  Calls body_free 7 body_give ∧
  Calls body_give 1 MirEvidenceBitmapMir.body_orderBits ∧
  Calls body_give 2 MirEvidenceBitmapMir.body_clearBit ∧
  Calls body_give 4 MirEvidenceBitmapMir.body_orderBits ∧
  Calls body_give 5 body_buddy ∧
  Calls body_give 6 MirEvidenceBitmapMir.body_length ∧
  Calls body_give 9 MirEvidenceBitmapMir.body_readBit ∧
  Calls body_give 12 MirEvidenceBitmapMir.body_clearBit ∧
  Calls body_give 14 MirEvidenceBitmapMir.body_setBit ∧
  Calls body_give 15 body_parent ∧
  Calls body_give 17 body_give ∧
  Calls body_mark 9 MirEvidenceBitmapMir.body_clearBit ∧
  Calls body_track 0 body_enabled ∧
  Calls body_track 5 body_addTracked ∧
  Calls body_untrack 0 body_enabled ∧
  Calls body_untrack 5 body_removeTracked ∧
  Calls body_reset 3 body_resetPolicy

open MirEvidenceBitmapMir in
def Bitmap :=
  Calls body_findBit 0 body_level ∧
  Calls body_findBit 1 body_firstBit ∧
  Calls body_findBit 4 body_height ∧
  Calls body_findBit 9 body_level ∧
  Calls body_findBit 11 body_firstBit ∧
  Calls body_setBit 0 body_height ∧
  Calls body_setBit 2 body_levelMut ∧
  Calls body_setBit 3 body_putWord ∧
  Calls body_setBit 4 body_propagate ∧
  Calls body_clearBit 0 body_height ∧
  Calls body_clearBit 2 body_levelMut ∧
  Calls body_clearBit 3 body_clearWord ∧
  Calls body_clearBit 4 body_propagate ∧
  Calls body_readBit 0 body_height ∧
  Calls body_readBit 2 body_level ∧
  Calls body_readBit 3 body_readWord ∧
  Calls body_length 0 body_height ∧
  Calls body_length 2 body_level ∧
  Calls body_level 0 body_height ∧
  Calls body_levelMut 0 body_height ∧
  Calls body_propagate 0 body_height ∧
  Calls body_propagate 3 body_height ∧
  Calls body_propagate 8 body_levelMut ∧
  Calls body_propagate 9 body_putWord ∧
  Calls body_propagate 11 body_levelMut ∧
  Calls body_propagate 12 body_clearWord ∧
  Calls body_firstBit 7 body_bitIndex ∧
  Calls body_putWord 1 body_bitIndex ∧
  Calls body_putWord 4 body_maskBit ∧
  Calls body_clearWord 1 body_bitIndex ∧
  Calls body_clearWord 6 body_maskBit ∧
  Calls body_readWord 1 body_bitIndex ∧
  Calls body_readWord 4 body_maskBit

open MirEvidenceBitmapMir in
def Lists :=
  Calls body_trackPagesNew 1 body_trackingNew ∧
  Calls body_closePages 9 body_closeSet ∧
  Calls body_bytesNeeded 0 body_width ∧
  Calls body_pageList 7 body_width ∧
  Calls body_listRange 1 body_bytesNeeded ∧
  Calls body_listEntry 2 body_pageId

open MirEvidenceUnpersistedMir in
def Pending :=
  Calls body_tryFree 3 body_take ∧
  Calls body_tryFree 6 MirEvidenceBuddyMir.body_releaseHelper ∧
  Calls body_trackPages 3 body_track ∧
  Calls body_flushTracking 3 body_takeTracking ∧
  Calls body_laterPages 3 body_later ∧
  Calls body_member 3 body_contains ∧
  Calls body_enqueue 3 body_recordData ∧
  Calls body_process 3 body_rangeData ∧
  Calls body_process 19 body_replaceData ∧
  Calls body_flushData 3 body_takeData ∧
  Calls body_purge 3 body_dropAfter

open MirEvidenceTableMir in
def Scan :=
  Calls body_durableSweep 0 MirEvidenceBitmapMir.body_width ∧
  Calls body_durableSweep 7 body_extractBoth ∧
  Calls body_durableSweep 14 body_extractBoth ∧
  Calls body_durableSweep 22 MirEvidenceHorizonMir.body_markWork ∧
  Calls body_durableRelease 2 MirEvidenceUnpersistedMir.body_member ∧
  Calls body_durableRelease 7 MirEvidenceBuddyMir.body_ignored ∧
  Calls body_durableRelease 8 MirEvidenceAllocationMir.body_free ∧
  Calls body_extract 40 MirEvidenceBitmapMir.body_pageList ∧
  Calls body_extractBoth 40 MirEvidenceBitmapMir.body_pageList ∧
  Calls body_volatileSweep 0 MirEvidenceBitmapMir.body_width ∧
  Calls body_volatileSweep 4 MirEvidenceHorizonMir.body_oldWork ∧
  Calls body_volatileSweep 7 MirEvidenceUnpersistedMir.body_process ∧
  Calls body_volatileSweep 8 body_systemSweep ∧
  Calls body_volatileSweep 21 MirEvidenceHorizonMir.body_markEach ∧
  Calls body_volatileRelease 1 MirEvidenceBuddyMir.body_ignored ∧
  Calls body_volatileRelease 2 MirEvidenceUnpersistedMir.body_tryFree ∧
  Calls body_systemSweep 5 MirEvidenceHorizonMir.body_oldWork ∧
  Calls body_systemSweep 33 MirEvidenceHorizonMir.body_pendingWork ∧
  Calls body_systemSweep 62 MirEvidenceBitmapMir.body_pageList ∧
  Calls body_systemSweep 75 MirEvidenceBuddyMir.body_ignored ∧
  Calls body_systemSweep 76 MirEvidenceUnpersistedMir.body_tryFree ∧
  Calls body_systemSweep 96 MirEvidenceBitmapMir.body_bytesNeeded

open MirEvidenceTableMir in
def Queues :=
  Calls body_writeAllocation 4 MirEvidenceBitmapMir.body_bytesNeeded ∧
  Calls body_storeData 1 body_storeFor ∧
  Calls body_storeFor 13 MirEvidenceBitmapMir.body_bytesNeeded ∧
  Calls body_postFilter 1 MirEvidenceUnpersistedMir.body_member ∧
  Calls body_storeSystem 0 MirEvidenceBitmapMir.body_width ∧
  Calls body_storeSystem 13 MirEvidencePathMir.body_openFlush ∧
  Calls body_systemPage 0 body_nextPage ∧
  Calls body_systemPage 15 MirEvidenceBitmapMir.body_bytesNeeded ∧
  Calls body_systemPage 17 MirEvidencePathMir.body_insertReserve ∧
  Calls body_systemPage 40 MirEvidenceUnpersistedMir.body_member ∧
  Calls body_saveAllocator 9 body_storeSystem

open MirEvidenceSaveMir in
def Floor :=
  Calls MirEvidenceHorizonMir.body_active 0 MirEvidenceTxReadMir.body_multiple ∧
  Calls MirEvidenceHorizonMir.body_active 2
    MirEvidenceStartMir.body_committedId ∧
  Calls MirEvidenceHorizonMir.body_flushAllocations 1
    MirEvidenceUnpersistedMir.body_flushTracking ∧
  Calls MirEvidenceHorizonMir.body_flushAllocations 18
    MirEvidenceTableMir.body_writeAllocation ∧
  Calls MirEvidenceHorizonMir.body_flushAllocations 24
    MirEvidenceTableMir.body_writeAllocation ∧
  Calls MirEvidenceHorizonMir.body_flushAllocations 32 body_deletions ∧
  Calls MirEvidenceHorizonMir.body_flushAllocations 35
    MirEvidenceHorizonMir.body_oldSave ∧
  Calls body_setPersistent 0 body_transfer ∧
  Calls body_removePin 0 MirEvidenceTxReadMir.body_decrement ∧
  Calls body_convertPin 3 MirEvidenceTxReadMir.body_activeCount ∧
  Calls body_convertPin 5 MirEvidenceTxReadMir.body_releaseActive ∧
  Calls body_convert 8 body_convertPin ∧
  Calls body_addEntry 6 body_newEntry ∧
  Calls body_deallocate 0 body_removeEntry ∧
  Calls body_deallocate 4 body_removePin ∧
  Calls body_onCommit 6 body_deallocate ∧
  Calls body_onCommit 10 body_invalidate ∧
  Calls body_onAbort 6 body_deallocate ∧
  Calls body_allocateSave 1 MirEvidenceTxReadMir.body_allocateRead ∧
  Calls body_allocateSave 8 MirEvidenceStartMir.body_guardId ∧
  Calls body_allocateSave 9 body_addEntry ∧
  Calls body_createSave 5 body_allocateSave ∧
  Calls body_createSave 13 MirEvidenceStartMir.body_dataRoot ∧
  Calls body_createSave 15 body_save ∧
  Calls body_saveId 0 MirEvidenceStartMir.body_guardId ∧
  Calls body_saveDrop 0 body_ownsPin ∧
  Calls body_saveDrop 4 body_removeEntry

open MirEvidenceSaveMir in
def Restore :=
  Calls body_restoreTables 2 body_restoreRoot ∧
  Calls body_persist 3 body_createSave ∧
  Calls body_persist 54 body_saveName ∧
  Calls body_persist 55 body_convert ∧
  Calls body_persist 59 body_saveName ∧
  Calls body_persist 60 body_saveId ∧
  Calls body_persist 61 body_created ∧
  Calls body_persist 63 body_saveName ∧
  Calls body_persist 75 body_saveName ∧
  Calls body_persist 81 body_saveName ∧
  Calls body_persist 82 body_setPersistent ∧
  Calls body_deleteSaved 43 body_deleted ∧
  Calls body_restore 6 body_saveName ∧
  Calls body_restore 7 body_localId ∧
  Calls body_restore 11 body_saveName ∧
  Calls body_restore 12 body_notValid ∧
  Calls body_restore 14 body_localKey ∧
  Calls body_restore 39 body_restoreInner ∧
  Calls body_restoreInner 3 body_savedRoot ∧
  Calls body_restoreInner 4 body_restoreTables ∧
  Calls body_restoreInner 6 body_saveId ∧
  Calls body_restoreInner 46 MirEvidenceBuddyMir.body_reset ∧
  Calls body_restoreInner 53 MirEvidenceAllocationMir.body_uncommitted ∧
  Calls body_restoreInner 65 MirEvidenceBuddyMir.body_ignored ∧
  Calls body_restoreInner 66 MirEvidenceAllocationMir.body_free ∧
  Calls body_restoreInner 99 MirEvidenceBitmapMir.body_pageList ∧
  Calls body_restoreInner 108 body_saveId ∧
  Calls body_restoreInner 109 MirEvidenceUnpersistedMir.body_laterPages ∧
  Calls body_restoreInner 123 body_saveName ∧
  Calls body_restoreInner 124 body_laterSaves ∧
  Calls body_restoreInner 128 body_invalidated ∧
  Calls body_restoreInner 139 body_saveName ∧
  Calls body_restoreInner 142 body_deleteSaved ∧
  Calls body_restoreInner 179 body_saveId ∧
  Calls body_applyCommit 4 body_onCommit

open MirEvidenceUnpersistedMir MirEvidenceTableMir MirEvidenceBitmapMir

-- The durable sweeps borrow the same closure twice. It must be the
-- closure created before locking the system namespace. Neither call
-- takes ownership. Block 7 is also the instantiation site.
def borrowed (pc : Nat) : Option (Nat × Nat) :=
  match MirView.fetch body_durableSweep pc with
  | some ⟨ss, .call _ [_, _, _, .move ⟨i, []⟩] _ _⟩ =>
    match ss.reverse with
    | .assign ⟨j, []⟩ (.borrow _ true ⟨k, []⟩) :: _ =>
      if j = i then (body_durableSweep.locals[i]?).map (fun t => (k, t)) else none
    | _ => none
  | _ => none

def borrows (pc : Nat) :=
  (borrowed pc).map Prod.fst = some 25 ∧
    (borrowed pc).map Prod.snd = body_extractBoth.locals[4]?

def creation :=
  (MirView.fetch body_durableSweep 4).bind fun b =>
    MirView.producer 25 b.statements.reverse

-- process is instantiated with volatileRelease. Its keep closure
-- captures &mut free_page. Check the actual receiver passed to
-- FnMut::call_mut against the receiver of that same volatileRelease.
def receiver :=
  match MirView.fetch body_keep 0 with
  | some ⟨_, .call ⟨"core::ops::FnMut::call_mut", _⟩
      [.move ⟨i, []⟩, .move ⟨_, []⟩] _ _⟩ => body_keep.locals[i]?
  | _ => none

def Callbacks :=
  Supplies body_volatileSweep 7 3 body_volatileRelease 1 ∧
  body_process.locals[4]? = some body_volatileRelease.func.item ∧
  Supplies body_process 14 1 body_keep 1 ∧
  receiver.isSome = true ∧ receiver = body_volatileRelease.locals[1]? ∧
  creation = some (body_durableRelease.func, 2) ∧ borrows 7 ∧ borrows 14 ∧
  Supplies body_systemSweep 7 2 body_systemStart 0 ∧
  Supplies body_storeSystem 13 2 body_systemPage 5 ∧
  MirEvidencePathMir.body_openFlush.locals[3]? = some body_systemPage.func.item ∧
  Supplies body_pageList 2 1 body_listCount 0 ∧
  Supplies body_pageList 3 1 body_listRange 1 ∧
  Supplies body_pageList 9 1 body_listEntry 0

def Law :=
  Private ∧ Reserve ∧ Recycle ∧ Bitmap ∧ Lists ∧
    Pending ∧ Scan ∧ Queues ∧ Floor ∧ Restore ∧ Callbacks

end MVCC.AllocatorCalls
