-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderCalls

namespace MirView

-- Last producer of a directly passed closure. Reject an intervening
-- overwrite (including through a projection) or storage change. The
-- call arguments and captured fields are checked in the path laws.
def producer (i : Nat) : List Statement → Option (Function × Nat)
  | [] => none
  | .assign p value :: rest =>
    if i = p.base then
      match p.fields, value with
      | [], .aggregate path ty fields => some (⟨path, ty⟩, fields.length)
      | _, _ => none
    else producer i rest
  | .live k :: rest | .dead k :: rest =>
    if k = i then none else producer i rest
  | .mention _ :: rest => producer i rest

def closureAt (b : Body) (pc index : Nat) :=
  match fetch b pc with
  | some ⟨stmts, .call _ args _ (some _)⟩ =>
    match args[index]? with
    | some (.move ⟨slot, []⟩) => producer slot stmts.reverse
    | _ => none
  | _ => none

def Supplies (b : Body) (pc index : Nat) (callee : Body) (fields : Nat) :=
  closureAt b pc index = some (callee.func, fields)

end MirView

namespace MVCC.WriterCalls

open MirView (Calls Supplies)
open MirEvidenceCommitMir MirEvidencePublishMir MirEvidenceTableMir
open MirEvidenceTxReadMir MirEvidenceFinishMir MirEvidenceStageMir
open MirEvidencePathMir MirEvidenceAllocationMir MirEvidenceUnpersistedMir
open MirEvidenceHorizonMir MirEvidenceSaveMir MirEvidenceBuddyMir
open MirEvidenceStartMir (body_durableId body_reserve body_guardEnd)

def Dispatch :=
  Calls body_commit 0 body_checkedCommit ∧
  Calls body_checkedCommit 0 body_isPoisoned ∧
  Calls body_checkedCommit 11 body_repair ∧
  Calls body_checkedCommit 18 body_latched ∧
  Calls body_latched 1 body_armLatch ∧
  Calls body_latched 2 body_helper ∧
  Calls body_latched 5 body_disarmLatch ∧
  Calls body_latchDrop 3 MirEvidenceFinishMir.body_invalidate ∧
  Calls body_helper 5 body_multiple ∧
  Calls body_helper 11 body_purge ∧
  Calls body_helper 17 body_flushAndClose ∧
  Calls body_helper 27 body_takePost ∧
  Calls body_helper 29 body_adopt ∧
  Calls body_helper 34 body_storeData ∧
  Calls body_helper 37 body_enqueue ∧
  Calls body_helper 47 body_durableCommit ∧
  Calls body_helper 48 body_volatileCommit ∧
  Calls body_helper 63 body_systemQueue ∧
  Calls body_helper 99 body_applyCommit

def Immediate :=
  Calls body_durableCommit 1 body_flushData ∧
  Calls body_durableCommit 7 body_storeFor ∧
  Calls body_durableCommit 22 body_oldest ∧
  Calls body_durableCommit 24 body_active ∧
  Calls body_durableCommit 31 body_durableSweep ∧
  Calls body_durableCommit 137 body_flushAllocations ∧
  Calls body_durableCommit 44 body_systemQueue ∧
  Calls body_durableCommit 46 body_updates ∧
  Calls body_durableCommit 59 body_marked ∧
  Calls body_durableCommit 62 body_createFlush ∧
  Calls body_saveAllocator 9 body_storeSystem ∧
  Calls body_durableCommit 69 MirEvidenceStageMir.body_finalize ∧
  Calls body_durableCommit 76 body_publish ∧
  Calls body_durableCommit 143 body_takePages ∧
  Calls body_durableCommit 85 MirEvidencePublishMir.body_clear ∧
  Calls body_durableCommit 97 MirEvidenceAllocationMir.body_free ∧
  Calls body_durableCommit 102 body_applyCommit ∧
  Calls body_durableCommit 107 body_multiple ∧
  Calls body_durableCommit 110 body_epilogue

def Deferred :=
  Calls body_volatileCommit 1 body_oldPending ∧
  Calls body_volatileCommit 3 body_volatileSweep ∧
  Calls body_volatileCommit 13 body_systemQueue ∧
  Calls body_volatileCommit 15 body_updates ∧
  Calls body_postFilter 1 body_member ∧
  Calls body_volatileCommit 34 body_storeSystem ∧
  Calls body_volatileCommit 40 body_updates ∧
  Calls body_volatileCommit 43 MirEvidenceStageMir.body_finalize ∧
  Calls body_volatileCommit 52 body_takePages ∧
  Calls body_volatileCommit 55 body_barrier ∧
  Calls body_volatileCommit 61 body_trackPages ∧
  Calls body_volatileCommit 68 body_durableId ∧
  Calls body_durableId 8 body_primarySlot ∧
  Calls body_volatileCommit 71 body_register ∧
  Calls body_volatileCommit 85 body_tryFree

def Second :=
  Calls body_epilogue 2 body_oldest ∧
  Calls body_epilogue 13 body_systemQueue ∧
  Calls body_epilogue 15 body_extract ∧
  Calls body_epilogue 24 body_updates ∧
  Calls body_epilogue 74 body_storeSystem ∧
  Calls body_epilogue 75 MirEvidenceStageMir.body_finalize ∧
  Calls body_epilogue 40 body_takePages ∧
  Calls body_epilogue 44 body_post ∧
  Calls body_epilogue 46 body_barrier ∧
  Calls body_epilogue 52 body_reserve ∧
  Calls body_epilogue 55 body_register ∧
  Calls body_epilogue 61 body_markWork

def Memory :=
  Calls body_publish 2 body_checkCache ∧
  Calls body_publish 28 body_primarySlot ∧
  Calls body_publish 31 body_secondarySlot ∧
  Calls body_publish 34 MirEvidencePublishMir.body_stage ∧
  Calls body_publish 56 body_swap ∧
  Calls body_publish 57 body_multiple ∧
  Calls body_publish 111 body_empty ∧
  Calls body_publish 116 body_secondarySlot ∧
  Calls body_barrier 2 body_checkCache ∧
  Calls body_barrier 11 body_extend ∧
  Calls body_barrier 18 MirEvidencePublishMir.body_stage ∧
  Calls body_register 0 body_sharedHeader ∧
  Calls body_register 9 body_addRef ∧
  Calls MirEvidencePublishMir.body_clear 11 body_removeRef

def Rollback :=
  Calls body_abort 0 body_repair ∧
  Calls body_repair 1 body_marked ∧
  Calls body_repair 3 MirEvidenceFinishMir.body_mark ∧
  Calls body_repair 4 body_rollback ∧
  Calls body_repair 9 body_cleared ∧
  Calls body_rollback 3 body_forgetRoots ∧
  Calls body_rollback 9 body_onAbort ∧
  Calls body_rollback 12 body_checkIo ∧
  Calls body_checkIo 1 body_checkCache ∧
  Calls body_checkCache 0 body_checkLatch ∧
  Calls body_rollback 19 body_rollPages ∧
  Calls body_rollback 22 body_rollGrowth ∧
  Calls body_rollPages 2 body_takePages ∧
  Calls body_takePages 1 body_takeAll ∧
  Calls body_rollPages 10 body_ignored ∧
  Calls body_rollPages 11 MirEvidenceBuddyMir.body_release

def Cleanup :=
  Calls body_dropTx 2 body_unwind ∧
  Calls body_dropTx 8 body_storage ∧
  Calls body_storage 1 body_checkCache ∧
  Calls body_dropTx 13 body_forgetRoots ∧
  Calls body_dropTx 16 body_repair ∧
  Calls body_dropTx 26 body_onAbort ∧
  Calls body_applyCommit 4 body_onCommit ∧
  Calls body_onAbort 6 MirEvidenceSaveMir.body_deallocate ∧
  Calls body_onCommit 6 MirEvidenceSaveMir.body_deallocate ∧
  Calls MirEvidenceTxReadMir.body_guardDrop 11 MirEvidenceStartMir.body_finalize ∧
  Calls body_guardEnd 1 MirEvidenceStartMir.body_release

-- Call argument indices are zero-based. Local 0 is the return place.
-- In the two generic callees the formal's instantiated type must be
-- the exact closure that was constructed by this caller.
def Callbacks :=
  Supplies body_durableCommit 30 2 body_durableNext 0 ∧
  Supplies body_durableCommit 62 2 body_saveAllocator 2 ∧
  body_createFlush.locals[3]? = some body_saveAllocator.func.item ∧
  Supplies body_volatileCommit 2 2 body_volatileNext 0 ∧
  Supplies body_volatileCommit 24 2 body_postFilter 1 ∧
  Supplies body_epilogue 3 2 body_afterNext 0 ∧
  Supplies body_epilogue 15 3 body_afterRelease 3 ∧
  body_extract.locals[4]? = some body_afterRelease.func.item

def Law :=
  Dispatch ∧ Immediate ∧ Deferred ∧ Second ∧ Memory ∧ Rollback ∧ Cleanup ∧ Callbacks

end MVCC.WriterCalls
