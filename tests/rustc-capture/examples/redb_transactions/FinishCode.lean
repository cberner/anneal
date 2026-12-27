-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Protocol
import FinishMir

namespace MVCC.FinishCode
open Flow FinishMir

def completed : Event := .store (member 1 7) (.lit 1)

def checkPoison :=
  [completed,
   Event.call 0 "transactions::WriteTransaction::is_poisoned" [.input 1]]

def checkTables := checkPoison ++ [.branch (.result 0) 0,
  locked 3 (member 1 5), unwrap 4 3, deref 5 (.result 4),
  .call 6 "alloc::collections::BTreeMap::<K, V, A>::is_empty" [field 5 0]]

def checkedAbort := [Event.call 11 repair.path [.input 1], tried 12 11]

def poisoned := checkedAbort ++ [arm 12 0, .drop (.input 1),
   err (.op "error::CommitError::TransactionPoisoned" [])]

-- Mark completed before entering the protocol. A poisoned transaction
-- or a leaked open table takes the abort path, including on error.
def failedAbort := checkedAbort ++
  [arm 12 1, errorExit 16 12, .drop (.input 1), .returned (.result 16)]

def Commit :=
  trace commit [] = some [
    .call 0 "transactions::WriteTransaction::commit_with" [.input 1, nothing],
    .returned (.result 0)] ∧
  trace checkedCommit [0, 1] = some (checkTables ++ [
    .branch (.result 6) 1, .drop (.result 4),
    .call 18 "transactions::WriteTransaction::commit_inner" [.input 1, .input 2],
    .drop (.input 1), .returned (.result 18)]) ∧
  trace checkedCommit [1, 0] = some
    (checkPoison ++ [.branch (.result 0) 1] ++ poisoned) ∧
  trace checkedCommit [0, 0, 0] = some
    (checkTables ++ [.branch (.result 6) 0, .drop (.result 4)] ++ poisoned) ∧
  trace checkedCommit [1, 1] = some
    (checkPoison ++ [.branch (.result 0) 1] ++ failedAbort) ∧
  trace checkedCommit [0, 0, 1] = some
    (checkTables ++ [.branch (.result 6) 0, .drop (.result 4)] ++ failedAbort)

def attempt :=
  [cloned 0 (member 1 1), .call 1 "transactions::AllocatorStateLatch::arm"
      [.result 0],
   .call 2 "transactions::WriteTransaction::commit_inner_helper" [.input 1, .input 2],
   .call 3 "core::result::Result::<T, E>::is_ok" [.result 2]]

def take := Event.call 0 "core::option::Option::<T>::take" [member 1 0]

def Latch :=
  trace latched [1, 0] = some (attempt ++ [
    .branch (.result 3) 1,
    .call 5 "transactions::AllocatorStateLatch::disarm" [.result 1],
    .branch (.lit 0) 0, .returned (.result 2)]) ∧
  trace latched [0, 1] = some (attempt ++ [
    .branch (.result 3) 0, .branch (.lit 1) 1,
    .drop (.result 1), .returned (.result 2)]) ∧
  trace armLatch [] = some [.returned
    (.op "transactions::AllocatorStateLatch" [just (.input 1)])] ∧
  trace disarmLatch [] = some [
    .drop (member 1 0), .store (member 1 0) nothing, .drop (.input 1),
    .returned unit] ∧
  trace latchDrop [0] = some [take, arm 0 0, .returned unit] ∧
  trace latchDrop [1] = some [take, arm 0 1, deref 2 (payload 0),
    .call 3 "tree_store::page_store::page_manager::TransactionalMemory::invalidate_allocator_state"
      [.result 2], .drop (payload 0), .returned unit] ∧
  events invalidate [] [0, 2, 4] = some [
    locked 0 (member 1 2), derefMut 2 (.result 1),
    .store (field 2 1)
      (.op "tree_store::page_store::page_manager::AllocatorState::Invalidated" []),
    drop 4 (.result 1), .returned unit]

def setRepair (n : Nat) :=
  [Event.call 0 "core::sync::atomic::Atomic::<bool>::store"
     [member 1 3, .lit n, .op "core::sync::atomic::Ordering::Release" []],
   .returned unit]

def repairing :=
  [deref 0 (member 1 1),
   .call 1 "tree_store::page_store::page_manager::TransactionalMemory::needs_repair"
     [.result 0], deref 2 (member 1 1),
   .call 3 "tree_store::page_store::page_manager::TransactionalMemory::mark_needs_repair"
     [.result 2],
   .call 4 "transactions::WriteTransaction::abort_inner_impl" [.input 1],
   .call 5 "core::result::Result::<T, E>::is_ok" [.result 4]]

def Abort :=
  trace abort [] = some [completed,
    .call 0 "transactions::WriteTransaction::abort_inner" [.input 1],
    .drop (.input 1), .returned (.result 0)] ∧
  trace marked [] = some [
    .call 0 "core::sync::atomic::Atomic::<bool>::load"
      [member 1 3, .op "core::sync::atomic::Ordering::Acquire" []],
    .returned (.result 0)] ∧
  trace mark [] = some (setRepair 1) ∧ trace cleared [] = some (setRepair 0) ∧
  trace repair [0] = some (repairing ++
    [.branch (.result 5) 0, .returned (.result 4)]) ∧
  trace repair [1, 1] = some (repairing ++
    [.branch (.result 5) 1, .branch (.result 1) 1, .returned (.result 4)]) ∧
  trace repair [1, 0] = some (repairing ++
    [.branch (.result 5) 1, .branch (.result 1) 0, deref 8 (member 1 1),
     .call 9 "tree_store::page_store::page_manager::TransactionalMemory::clear_needs_repair"
       [.result 8], .returned (.result 4)])

def forget (i k : Nat) : Event :=
  .call i "tree_store::table_tree::TableTreeMut::clear_root_updates_and_close"
    [field k 3]

def discard :=
  [locked 0 (member 1 5), unwrap 1 0, derefMut 2 (.result 1), forget 3 2,
   .drop (.result 1), locked 5 (member 1 16), unwrap 6 5, derefMut 7 (.result 6),
   deref 8 (member 1 0),
   .call 9 "transactions::SavepointTransactionState::apply_on_abort"
     [.result 7, .result 8], .drop (.result 6), deref 11 (member 1 1),
   .call 12 "tree_store::page_store::page_manager::TransactionalMemory::check_io_errors"
     [.result 11], tried 13 12]

def reclaim := discard ++ [arm 13 0,
   .call 29 "transactions::WriteTransaction::page_allocator" [.input 1],
   .call 19 "tree_store::page_store::page_manager::PageAllocator::rollback_all"
     [.result 29], .drop (.result 29), deref 21 (member 1 1),
   .call 22 "tree_store::page_store::page_manager::TransactionalMemory::rollback_growth"
     [.result 21, member 1 2], tried 23 22]

def Rollback :=
  trace forgetRoots [] = some [
    .call 0 "alloc::collections::BTreeMap::<K, V, A>::clear" [member 1 3],
    deref 1 (member 1 5),
    .call 2 "tree_store::page_store::base::PageTracker::close" [.result 1],
    unwrap 3 2, .drop (.result 3), .returned unit] ∧
  trace rollback [1] = some (discard ++
    [arm 13 1, errorExit 17 13, .returned (.result 17)]) ∧
  trace rollback [0, 0] = some (reclaim ++ [arm 23 0, returnedUnit]) ∧
  trace rollback [0, 1] = some (reclaim ++
    [arm 23 1, errorExit 26 23, .returned (.result 26)])

def cleanup :=
  [locked 22 (member 1 16), unwrap 23 22, derefMut 24 (.result 23),
   deref 25 (member 1 0),
   .call 26 "transactions::SavepointTransactionState::apply_on_abort"
     [.result 24, .result 25], .drop (.result 23), .returned unit]

def incomplete := [Event.branch (member 1 7) 0, .call 2 "panicking" []]

def storage := incomplete ++ [.branch (.result 2) 0, deref 7 (member 1 1),
   .call 8 "tree_store::page_store::page_manager::TransactionalMemory::storage_failure"
     [.result 7]]

def implicitAbort := storage ++ [.branch (.result 8) 0,
   .call 16 "transactions::WriteTransaction::abort_inner" [.input 1]]

def DropPaths :=
  trace dropTx [1] = some (.branch (member 1 7) 1 :: cleanup) ∧
  trace dropTx [0, 1] = some (incomplete ++ [
    .branch (.result 2) 1, deref 4 (member 1 1),
    .call 5 "tree_store::page_store::page_manager::TransactionalMemory::mark_needs_repair"
      [.result 4]] ++ cleanup) ∧
  trace dropTx [0, 0, 1] = some (storage ++ [
    .branch (.result 8) 1, locked 10 (member 1 5), unwrap 11 10,
    derefMut 12 (.result 11), forget 13 12, .drop (.result 11)] ++ cleanup) ∧
  trace dropTx [0, 0, 0, 0] = some (implicitAbort ++ [arm 16 0] ++ cleanup) ∧
  trace dropTx [0, 0, 0, 1] = some
    (implicitAbort ++ [arm 16 1, .drop (payload 16)] ++ cleanup)

-- Drop tests the same backend flag as abort_inner_impl. Both take
-- the same memory receiver and dereference the same storage field.
-- The intervening directory close and tracker cleanup are local.
def load (i : Nat) (x : Value) :=
  Event.call i "core::sync::atomic::Atomic::<bool>::load"
    [x, .op "core::sync::atomic::Ordering::Acquire" []]

def backend := [deref 0 (member 1 1), .call 1 checkCache.path [.result 0]]

def Checks :=
  trace unwind [] = some [.returned (.lit 0)] ∧
  trace isPoisoned [] = some [load 0 (member 1 9), .returned (.result 0)] ∧
  trace FinishMir.storage [] = some (backend ++ [
    .call 2 "core::result::Result::<T, E>::is_err" [.result 1],
    .drop (.result 1), .returned (.result 2)]) ∧
  trace checkIo [] = some (backend ++ [.returned (.result 1)]) ∧
  trace checkCache [] =
    some [.call 0 checkLatch.path [member 1 0], .returned (.result 0)] ∧
  trace checkLatch [0] =
    some [load 0 (member 1 1), .branch (.result 0) 0, returnedUnit] ∧
  trace checkLatch [1, 0] = some [load 0 (member 1 1), .branch (.result 0) 1,
    load 2 (member 1 2), .branch (.result 2) 0, err (.op "error::StorageError::PreviousIo" [])]

def beginDrain :=
  [deref 0 (member 1 0),
   .call 1 "tree_store::page_store::page_manager::TransactionalMemory::debug_assert_no_dirty_pages"
     [.result 0],
   .call 2 "tree_store::page_store::page_manager::PageAllocator::take_allocated_since_commit"
     [.input 1],
   .call 3 "core::iter::IntoIterator::into_iter" [.result 2]]

def iteration :=
  [Event.call 5 "core::iter::Iterator::next" [.input 10],
   arm 5 1, deref 8 (member 1 0),
   .call 10 "tree_store::page_store::base::PageTracker::ignore" [],
   .call 11 "tree_store::page_store::page_manager::TransactionalMemory::free"
     [.result 8, payload 5, .result 10], .drop (.result 10), .stopped 5]

def compareSize :=
  [locked 0 (member 1 2), unwrap 1 0, deref 2 (.result 1),
   .call 3 "tree_store::page_store::header::DatabaseHeader::layout" [field 2 0],
   .call 4 "tree_store::page_store::layout::DatabaseLayout::len" [.result 3],
   .call 5 "tree_store::page_store::layout::DatabaseLayout::len" [.input 2]]

def resize := compareSize ++ [.branch (.op "Gt" [.result 4, .result 5]) 1,
  deref 7 (member 1 1),
  .call 8 "tree_store::page_store::layout::DatabaseLayout::len" [.input 2],
  .call 9 "tree_store::page_store::cached_file::PagedCachedFile::resize"
    [.result 7, .result 8], tried 10 9]

def Pages :=
  trace takePages [] = some [deref 0 (member 1 2),
    .call 1 "tree_store::page_store::page_manager::UncommittedPages::take_all"
      [.result 0], .returned (.result 1)] ∧
  trace rollPages [0] = some (beginDrain ++ [
    .call 5 "core::iter::Iterator::next" [.result 3], arm 5 0,
    .drop (.result 2), .returned unit]) ∧
  origins rollPages 0 5 [] [1, 10] = some [.input 1, .result 3] ∧
  turn rollPages 5 [1] = some iteration ∧
  (match run rollPages (some 5) (step rollPages none 5 .input [1] id) with
   | .done _ env => [1, 10].map env = [.input 1, .input 10]
   | _ => False) ∧
  trace rollGrowth [0] = some (compareSize ++ [
    .branch (.op "Gt" [.result 4, .result 5]) 0, .drop (.result 1), returnedUnit]) ∧
  trace rollGrowth [1, 1] = some (resize ++ [arm 10 1, errorExit 14 10,
    .drop (.result 1), .returned (.result 14)]) ∧
  trace rollGrowth [1, 0] = some (resize ++ [arm 10 0, derefMut 26 (.result 1),
    .call 16 "tree_store::page_store::page_manager::InMemoryState::allocators_mut"
      [.result 26],
    .call 17 "tree_store::page_store::region::Allocators::resize_to"
      [.result 16, .input 2], derefMut 18 (.result 1),
    .call 19 "tree_store::page_store::header::DatabaseHeader::set_layout"
      [field 18 0, .input 2], .drop (.result 1), returnedUnit])

-- Interpret the back edge once per item. The iterator contract is a
-- permutation of take_all with no repetition. Its order is arbitrary.
def releaseOne {Page : Type} (p : Page) (log : List Event) :=
  log.filterMap fun event => match event with
    | .call 11 _ [.result 8, .field (.result 5) 0, .result 10] => some p
    | _ => none

def drain {Page : Type} : List Page → Option (List Page)
  | [] => some []
  | p :: rest =>
    (turn rollPages 5 [1]).bind fun log =>
      (drain rest).map fun tail => releaseOne p log ++ tail

def DrainsAll := ∀ (Page : Type) (pages : List Page), drain pages = some pages

def Law :=
  Commit ∧ Latch ∧ Abort ∧ Rollback ∧ DropPaths ∧ Checks ∧ Pages ∧ DrainsAll

end MVCC.FinishCode
