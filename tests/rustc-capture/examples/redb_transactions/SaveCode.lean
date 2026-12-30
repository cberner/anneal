-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import QueueCode
import TrackingCode
import ReadCode
import SaveMir
import StartMir

namespace MVCC.SaveCode
open Flow ReclaimCode SaveMir

def Register :=
  trace allocateSave [0] = some [cloned 0 (member 1 0),
    .call 1 TxReadMir.allocateRead.path [.result 0, member 1 1],
    tried 2 1, arm 2 0, deref 12 (member 1 0),
    .call 8 StartMir.guardId.path [component 2 0],
    .call 9 addEntry.path [.result 12, .result 8],
    ok (.op "tuple" [field 9 0, field 9 1, component 2 0])] ∧
  trace createSave [0, 0] = some [locked 0 (member 1 5), unwrap 1 0,
    .call 2 "core::sync::atomic::Atomic::<bool>::load"
      [member 1 8, .op "core::sync::atomic::Ordering::Acquire" []],
    .branch (.result 2) 0, .call 5 allocateSave.path [.input 1], tried 6 5,
    arm 6 0, .drop (.result 1), deref 12 (member 1 1),
    .call 13 StartMir.dataRoot.path [.result 12], deref 14 (member 1 1),
    .call 15 save.path
      [.result 14, component 6 0, component 6 1, component 6 2, .result 13],
    ok (.result 15)] ∧
  trace save [] = some [
    .call 0 "tree_store::page_store::page_manager::TransactionalMemory::get_version"
      [.input 1], .returned (.op "tree_store::page_store::savepoint::Savepoint"
        [.result 0, .input 2, .input 3, .input 4, .input 5])] ∧
  trace saveName [] = some [.returned (member 1 1)] ∧
  trace localKey [] = some [.returned (member 1 2)] ∧
  trace saveId [] = some [.call 0 StartMir.guardId.path [member 1 3],
    .returned (.result 0)] ∧
  trace savedRoot [] = some [.returned (member 1 4)] ∧
  trace addEntry [] = some (HorizonCode.guard ++ [
    .call 3 "transaction_tracker::SavepointId::next" [field 2 0],
    derefMut 4 (.result 1), .store (field 4 0) (.result 3),
    derefMut 5 (.result 1), .call 6 newEntry.path [.result 5, .result 3, .input 2],
    .drop (.result 1), .returned (pair (.result 3) (.result 6))]) ∧
  trace newEntry [1] = some [
    .call 0 "core::num::<impl u64>::checked_add" [.field (member 1 1) 0, .lit 1],
    .call 1 "core::option::Option::<T>::unwrap" [.result 0],
    .store (member 1 1) (.op "transaction_tracker::LocalSavepointId" [.result 1]),
    TrackingCode.insert 2 (member 1 6) (.input 2)
      (.op "transaction_tracker::SavepointRegistration" [member 1 1, .input 3]),
    .call 3 "core::option::Option::<T>::is_none" [.result 2],
    .branch (.result 3) 1, .returned (member 1 1)]

def pinTest := Event.call 0 ownsPin.path [member 1 3]

def ownership (bit : Nat) := trace ownsPin [0, bit] = some [
  .branch (.tag (.input 1)) 0,
  .call 2 "core::option::Option::<T>::is_some" [member 1 2],
  .branch (.result 2) bit, .returned (.lit bit)]

-- Transfer the active read to the database by taking the guard's
-- memory. Dropping the now empty guard cannot decrement a second time.
def Drop :=
  trace setPersistent [] =
    some [.call 0 transfer.path [member 1 3], .returned unit] ∧
  trace transfer [0] = some [.branch (.tag (.input 1)) 0,
    .call 3 "core::option::Option::<T>::take" [member 1 2],
    drop 4 (.result 3), .returned unit] ∧
  ownership 0 ∧ ownership 1 ∧
  trace TxReadMir.guardDrop [0, 0] = some [
    .branch (.tag (.input 1)) 0, .branch (.tag (member 1 2)) 0, .returned unit] ∧
  trace saveDrop [0] = some [pinTest, .branch (.result 0) 0, .returned unit] ∧
  trace saveDrop [1] = some [pinTest, .branch (.result 0) 1,
    .call 2 "db::TransactionGuard::tracker" [member 1 3], deref 3 (.result 2),
    .call 4 removeEntry.path [.result 3, member 1 1], .returned unit] ∧
  trace removeEntry [] = some (TrackingCode.modify ++ [
    TrackingCode.mapRemove 3 (field 2 6) (.input 2), derefMut 4 (.result 1),
    TrackingCode.setRemove 5 (field 4 7), .drop (.result 1), .returned unit])

def increase (i j k id : Nat) :=
  let sum := add (.result j)
  [Event.call i "alloc::collections::BTreeMap::<K, V, A>::entry"
    [member 1 k, .input id],
   .call j "alloc::collections::btree_map::Entry::<'a, K, V, A>::or_insert"
     [.result i, .lit 0], .check (.field sum 1) false,
   .store (.result j) (.field sum 0)]

def converted := increase 0 1 3 3 ++ [
  .call 3 "transaction_tracker::State::active_transaction_lock_references"
    [.input 1, .input 3]]

def removed :=
  let sub := Value.op "SubWithOverflow" [.result 2, .lit 1]
  [Event.call 0 TxReadMir.decrement.path [.input 1, .input 2],
   .call 1 "alloc::collections::BTreeMap::<K, V, A>::get_mut"
     [member 1 3, .input 2],
   .call 2 "core::option::Option::<T>::unwrap" [.result 1],
   .check (.field sub 1) false, .store (.result 2) (.field sub 0)]

-- Converting increments only the persistent subset. The original
-- count in live_read_transactions still contributes to the cutoff.
def Pins :=
  trace addPin [] = some (increase 0 1 2 2 ++ increase 3 4 3 2 ++
    [.returned unit]) ∧
  trace convert [] = some (HorizonCode.guard ++ [
    .call 3 "alloc::collections::BTreeMap::<K, V, A>::get" [field 2 6, .input 3],
    .call 4 "core::option::Option::<T>::unwrap" [.result 3],
    derefMut 5 (.result 1), .call 6 "alloc::collections::BTreeSet::<T, A>::insert"
      [field 5 7, .input 3], derefMut 7 (.result 1),
    .call 8 convertPin.path [.result 7, .input 2, field 4 1], .drop (.result 1),
    .returned unit]) ∧
  trace convertPin [0] =
    some (converted ++ [ReadCode.countTest 3 0 0, .returned unit]) ∧
  trace convertPin [1] = some (converted ++ [ReadCode.countTest 3 0 1,
    .call 5 "transaction_tracker::State::release_active_transaction_lock"
      [.input 2, .input 3], .returned unit]) ∧
  trace deallocate [] = some [.call 0 removeEntry.path [.input 1, .input 2],
    locked 1 (member 1 0), unwrap 2 1, derefMut 3 (.result 2),
    .call 4 removePin.path [.result 3, .input 3], .drop (.result 2), .returned unit] ∧
  trace removePin [0] =
    some (removed ++ [ReadCode.countTest 2 0 0, .returned unit]) ∧
  trace removePin [1] = some (removed ++ [ReadCode.countTest 2 0 1,
    TrackingCode.mapRemove 5 (member 1 3) (.input 2), .returned unit])

def staged := Value.name "transactions::SAVEPOINT_TABLE"

def name := Value.op "transaction_tracker::SavepointId" [.input 2]

def Stage :=
  sectionEvents persist 0 73 [0, 0, 0, 0, 0, 0, 0, 0]
    [3, 4, 38, 81, 44, 45, 82, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61] =
    some [.call 3 createSave.path [.input 1], tried 4 3,
      table 38 (.result 37) staged, .call 81 saveName.path [payload 4],
      .call 44 "tree_store::page_store::savepoint::SerializedSavepoint::<'_>::from_savepoint"
        [payload 4],
      .call 45 "transactions::SystemTable::<'s, K, V>::insert"
        [payload 39, .result 81, .result 44],
      .call 82 setPersistent.path [payload 4], deref 52 (member 1 0),
      deref 53 (member 1 1), .call 54 saveName.path [payload 4],
      .call 55 convert.path [.result 52, .result 53, .result 54],
      locked 56 (member 1 16), unwrap 57 56, derefMut 58 (.result 57),
      .call 59 saveName.path [payload 4], .call 60 saveId.path [payload 4],
      .call 61 created.path [.result 58, .result 59, .result 60], .stopped 73] ∧
  sectionEvents deleteSaved 0 57 [0, 0, 0, 0, 0, 1, 0, 0]
    [14, 62, 26, 27, 67, 68, 41, 42, 43] =
    some [table 14 (.result 60) staged,
      .call 62 "transactions::SystemTable::<'s, K, V>::get" [payload 15, name],
      value 26 (component 20 0),
      .call 27 "tree_store::page_store::savepoint::SerializedSavepoint::<'_>::get_ids"
        [.result 26],
      .call 67 "transactions::SystemTable::<'s, K, V>::remove" [payload 15, name],
      locked 68 (member 1 16), unwrap 41 68, derefMut 42 (.result 41),
      .call 43 deleted.path [.result 42, component 28 0, component 28 1],
      .stopped 57] ∧
  trace created [] = some [.call 0 "alloc::collections::BTreeSet::<T, A>::insert"
    [member 1 0, pair (.input 2) (.input 3)], .returned unit] ∧
  trace deleted [] = some [push 0 (member 1 1) (pair (.input 2) (.input 3)),
    .returned unit] ∧
  trace invalidated [] = some [extend 0 (member 1 2) (.input 2), .returned unit] ∧
  trace deletions [] = some [deref 0 (member 1 1),
    .call 1 "core::slice::<impl [T]>::iter" [.result 0],
    .call 2 "core::iter::Iterator::map" [.result 1, .op deletion.path []],
    .call 3 "core::iter::Iterator::collect" [.result 2], .returned (.result 3)] ∧
  trace deletion [] = some [.returned (member 2 0)]

def release := [iterator 1 (.result 0), next 3 (.result 1), arm 3 1,
  .call 6 deallocate.path [.input 2, component 3 0, component 3 1],
  next 3 (.result 1), arm 3 0, .drop (.result 1)]

def Apply :=
  trace applyCommit [] = some [locked 0 (member 1 16), unwrap 1 0,
    derefMut 2 (.result 1), deref 3 (member 1 0),
    .call 4 onCommit.path [.result 2, .result 3], .drop (.result 1),
    .returned unit] ∧
  trace onCommit [1, 0] =
    some ([QueueCode.drain 0 (member 1 1) QueueCode.all] ++ release ++ [
      .call 9 "core::mem::take" [member 1 2],
      .call 10 invalidate.path [.input 2, .result 9],
      .call 11 "alloc::collections::BTreeSet::<T, A>::clear" [member 1 0],
      .returned unit]) ∧
  trace onAbort [1, 0] = some ([Event.call 0 "core::mem::take" [member 1 0]]
    ++ release ++ [.call 9 "alloc::vec::Vec::<T, A>::clear" [member 1 1],
      .call 10 "alloc::collections::BTreeSet::<T, A>::clear" [member 1 2],
      .returned unit]) ∧
  trace invalidate [1, 0] = some (TrackingCode.lockedState ++ [
    iterator 2 (.input 2), next 4 (.result 2), arm 4 1, derefMut 7 (.result 1),
    TrackingCode.mapRemove 9 (field 7 6) (payload 4), derefMut 10 (.result 1),
    .call 11 "alloc::collections::BTreeSet::<T, A>::remove" [field 10 7, payload 4],
    next 4 (.result 2), arm 4 0, .drop (.result 2), .drop (.result 1),
    .returned unit])

def Law := Register ∧ Drop ∧ Pins ∧ Stage ∧ Apply

end MVCC.SaveCode
