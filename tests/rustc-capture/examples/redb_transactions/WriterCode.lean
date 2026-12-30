-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Protocol
import StartMir
import TxReadMir

namespace MVCC.WriterCode
open Flow StartMir

-- In the one-thread model the blocking acquisition can complete only
-- on the free arm. A busy try_take returns false without a store.
-- The promoted constants in the two comparisons denote Free. The one
-- checked by issue_write_transaction_id denotes Initializing.
def initializing : Value :=
  .op "transaction_tracker::WriteSlotState::Initializing" []

def tracker := [locked 0 (member 1 0), unwrap 1 0]

def testSlot := tracker ++
  [deref 2 (.result 1),
   .call 3 "core::cmp::PartialEq::ne"
     [field 2 5, .name "transaction_tracker::TransactionTracker::try_take_write_slot::promoted[0]"]]

def Acquire :=
  trace beginWrite [] = some [
    .call 0 "db::Database::begin_write_with" [.input 1, nothing, nothing],
    .returned (.result 0)] ∧
  trace writeWith [] = some [
    .call 0 "db::begin_write_with_allocation_policy"
      [member 1 1, member 1 0, .input 2, .input 3,
       .op "tree_store::page_store::page_manager::AllocationPolicy::Default" []],
    .returned (.result 0)] ∧
  events allocateWriter [0, 0] [18, 8, 19] = some [
    cloned 18 (.input 1), .call 8 "db::WriteSlot::take" [.result 18],
    .call 19 "db::begin_write_holding"
      [.input 1, .input 2, .result 8, payload 10, .input 4, .input 5],
    .returned (.result 19)] ∧
  trace slot [] = some [deref 0 (.input 1),
    .call 1 "transaction_tracker::TransactionTracker::take_write_slot" [.result 0],
    .returned (.op "db::WriteSlot" [.input 1])] ∧
  trace takeSlot [0] = some (tracker ++ [deref 3 (.result 1),
    .call 4 "core::cmp::PartialEq::ne"
      [field 3 5, .name "transaction_tracker::TransactionTracker::take_write_slot::promoted[0]"],
    .branch (.result 4) 0, derefMut 9 (.result 1),
    .store (field 9 5) initializing, .drop (.result 1), .returned unit]) ∧
  trace trySlot [] = some [deref 0 (.input 1),
    .call 1 "transaction_tracker::TransactionTracker::try_take_write_slot" [.result 0],
    .call 2 "core::bool::<impl bool>::then"
      [.result 1, .op "db::WriteSlot::try_take::{closure#0}" [.input 1]],
    .returned (.result 2)] ∧
  trace tryTake [0] = some (testSlot ++ [.branch (.result 3) 0,
    derefMut 6 (.result 1), .store (field 6 5) initializing,
    .drop (.result 1), .returned (.lit 1)]) ∧
  trace tryTake [1] = some (testSlot ++
    [.branch (.result 3) 1, .drop (.result 1), .returned (.lit 0)])

def equal (i : Nat) (x y : Value) : Event :=
  .call i "core::cmp::PartialEq::eq"
    [.field (pair x y) 0, .field (pair x y) 1]

def live (v : Value) : Value :=
  .op "transaction_tracker::WriteSlotState::Live" [v]

def CheckId :=
  trace issue [1] = some (tracker ++ [deref 2 (.result 1),
    equal 3 (field 2 5)
      (.name "transaction_tracker::TransactionTracker::issue_write_transaction_id::promoted[0]"),
    .branch (.result 3) 1, deref 5 (.result 1),
    .call 7 "core::cmp::Ord::max" [field 5 4, .input 2],
    derefMut 8 (.result 1), .store (field 8 4) (.result 7),
    derefMut 9 (.result 1),
    .call 10 "transaction_tracker::TransactionId::increment" [field 9 4],
    derefMut 11 (.result 1), .store (field 11 5) (live (.result 10)),
    .drop (.result 1), .returned (.result 10)]) ∧
  trace bump [] = some [
    .call 0 "transaction_tracker::TransactionId::next" [.input 1],
    .store (.input 1) (.result 0), .returned (.result 0)] ∧
  trace reserve [1, 1] = some (tracker ++ [deref 2 (.result 1),
    equal 3 (field 2 5) (live (.input 3)),
    .branch (.result 3) 1, deref 5 (.result 1),
    .call 7 "transaction_tracker::TransactionId::next" [field 5 4],
    equal 8 (.input 2) (.result 7), .branch (.result 8) 1,
    derefMut 10 (.result 1), .store (field 10 4) (.input 2),
    .drop (.result 1), .returned unit])

def lastId := [locked 0 (member 1 2), checkedLock 1 0, tried 2 1,
               arm 2 0, deref 12 (payload 2)]

def root (index : Nat) :=
  [locked 0 (member 1 2), unwrap 1 0, deref 2 (.result 1),
   .call 3 "tree_store::page_store::page_manager::InMemoryState::latest_slot"
     [.result 2], .drop (.result 1), .returned (field 3 index)]

def Roots :=
  trace committedId [0] = some (lastId ++ [
    .call 8 "tree_store::page_store::page_manager::InMemoryState::latest_slot"
      [.result 12], .drop (payload 2), ok (field 8 3)]) ∧
  trace durableId [0] = some (lastId ++ [
    .call 8 "tree_store::page_store::header::DatabaseHeader::primary_slot"
      [field 12 0], .drop (payload 2), ok (field 8 3)]) ∧
  trace dataRoot [] = some (root 1) ∧
  trace systemRoot [] = some (root 2)

def validate :=
  [deref 0 (.input 4), .call 1 "db::sync_to_latest_commit"
      [.input 2, .result 0, .input 5], tried 2 1, arm 2 0, deref 58 (.input 2),
   .call 8 "tree_store::page_store::page_manager::TransactionalMemory::check_io_errors"
      [.result 58], tried 9 8, arm 9 0, deref 59 (.input 2),
   .call 14 "tree_store::page_store::page_manager::TransactionalMemory::allocator_state_invalidated"
      [.result 59]]

def defaultTransaction : Value :=
  .op "transactions::WriteTransaction"
    [.input 2, .result 15, .result 7, .result 16, .result 0,
     .result 17, .result 18, .lit 0, .result 19, .result 20,
     .op "transactions::InternalDurability::Immediate" [], .lit 0,
     .op "tree_store::page_store::page_manager::ShrinkPolicy::Default" [],
     .result 23, .op "transactions::PostCommitFree::Enabled" [],
     nothing, .result 25]

-- Local sync has no external commit to import. Reject an invalidated
-- allocator before issuing an id, including after a late commit error.
def Initialize :=
  trace holding [0, 0, 0, 0, 0, 0, 0] = some (validate ++
    [.branch (.result 14) 0, deref 19 (.input 1), deref 20 (.input 2),
     .call 21 "tree_store::page_store::page_manager::TransactionalMemory::get_last_committed_transaction_id"
       [.result 20], tried 22 21, arm 22 0, deref 24 (.input 4),
     .call 27 "transaction_tracker::TransactionTracker::issue_write_transaction_id"
       [.result 19, payload 22, .result 24],
     .call 60 "db::TransactionGuard::new_write" [.result 27, .input 3, .input 4],
     cloned 29 (.input 1), cloned 30 (.input 2),
     .call 31 "transactions::WriteTransaction::new"
       [.result 60, .result 29, .result 30, .input 6],
     tried 32 31, arm 32 0,
     .call 61 "core::option::Option::<T>::is_some" [payload 2],
     .branch (.result 61) 0, .branch (.tag (payload 2)) 0, ok (payload 32)]) ∧
  slice holding 0 16 [0, 0, 1] = some (validate ++
    [.branch (.result 14) 1, .stopped 16]) ∧
  events holding [0, 0, 1, 1, 1] [27, 31] = some [err (.result 17)] ∧
  trace invalid [] = some [locked 0 (member 1 2), unwrap 1 0,
    deref 2 (.result 1),
    .call 3 "tree_store::page_store::page_manager::AllocatorState::is_invalidated"
      [field 2 1], .drop (.result 1), .returned (.result 3)] ∧
  trace writeGuard [] = some [.returned (.op "db::TransactionGuard::Write"
    [.input 1, .input 3, .input 2])] ∧
  trace guardId [1] = some [.branch (.tag (.input 1)) 1, .returned (member 1 0)] ∧
  events newTransaction [] [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15,
      16, 17, 18] = some [
    .call 0 "db::TransactionGuard::id" [.input 1],
    .call 1 "alloc::sync::Arc::<T>::new" [.input 1], deref 2 (.input 3),
    .call 3 "tree_store::page_store::page_manager::TransactionalMemory::get_data_root"
      [.result 2], deref 4 (.input 3),
    .call 5 "tree_store::page_store::page_manager::TransactionalMemory::get_system_root"
      [.result 4], cloned 8 (.input 3),
    .call 9 "tree_store::page_store::page_manager::PageAllocator::new"
      [.result 8, .input 4], cloned 10 (.result 1), cloned 11 (.result 9),
    .call 12 "transactions::TableNamespace::new" [.result 3, .result 10, .result 11],
    cloned 13 (.result 1),
    .call 14 "transactions::SystemNamespace::new" [.result 5, .result 13, .result 9],
    cloned 15 (.input 3), cloned 16 (.result 1),
    .call 17 "sync::spin::Mutex::<T>::new" [.result 12],
    .call 18 "sync::spin::Mutex::<T>::new" [.result 14],
    ok defaultTransaction]

def free (state : Nat) :=
  tracker ++ [deref 2 (.result 1), .branch (.tag (field 2 5)) state,
    .branch (.lit 1) 1, derefMut 8 (.result 1),
    .store (field 8 5) (.op "transaction_tracker::WriteSlotState::Free" []),
    .call 9 "sync::spin::Condvar::notify_one" [member 1 1],
    derefMut 10 (.result 1), .call 11 "core::option::Option::<T>::take"
      [field 10 10], .drop (.result 1), .returned (.result 11)]

-- Include both the successful writer's finalization and the direct
-- release from Initializing. The database itself remains open.
def Release :=
  trace TxReadMir.guardDrop [1] = some [.branch (.tag (.input 1)) 1,
    deref 3 (.field (member 1 2) 0),
    .call 11 "transaction_tracker::TransactionTracker::begin_finalizing" [.result 3],
    .returned unit] ∧
  trace finalize [2, 1] = some (tracker ++
    [deref 2 (.result 1), .branch (.tag (field 2 5)) 2, .branch (.lit 1) 1,
     derefMut 8 (.result 1),
     .store (field 8 5) (.op "transaction_tracker::WriteSlotState::Finalizing" []),
     .drop (.result 1), .returned unit]) ∧
  trace guardEnd [0] = some [deref 0 (member 1 0),
    .call 1 "transaction_tracker::TransactionTracker::end_write_transaction" [.result 0],
    arm 1 0, .returned unit] ∧
  trace release [3, 1] = some (free 3) ∧ trace release [1, 1] = some (free 1)

def Law := Acquire ∧ CheckId ∧ Roots ∧ Initialize ∧ Release

end MVCC.WriterCode
