-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DraftMir
import StageMir
import TxReadMir
import SaveMir
import Protocol

namespace MVCC.Isolation.DraftCode
open Flow

-- Table::get and Table::range both borrow the writer's BtreeMut.
-- read_tree takes its live root and clones its own guard. An independent
-- Database::begin_read would instead install the published root.
def start (b : Nat) :=
  [Event.call 0 DraftMir.readTree.path [.input 1], tried 1 0, arm 1 b]

-- StageCode.Open calls set_dirty while holding the tables lock. The
-- savepoint check takes that same lock, observes the same writer field
-- and returns before allocating a name. With no live savepoints the
-- open also disables allocation tracking for the rest of this writer.
def mark (b : Nat) :=
  [Event.call 0 "core::sync::atomic::Atomic::<bool>::store"
    [member 2 8, .lit 1, .op "core::sync::atomic::Ordering::Release" []],
    deref 1 (member 2 0), .call 2 DraftMir.any.path [.result 1],
    .branch (.result 2) b]

def Mark :=
  DraftMir.mark.path = "transactions::TableNamespace::set_dirty" ∧
  trace DraftMir.mark [0] = some (mark 0 ++ [
    deref 5 (member 1 1), .call 6 DraftMir.disable.path [.result 5],
    .returned unit]) ∧
  trace DraftMir.mark [1] = some (mark 1 ++ [.returned unit]) ∧
  trace DraftMir.any [] = some [
    locked 0 (member 1 0), unwrap 1 0, deref 2 (.result 1),
    .call 3 "alloc::collections::BTreeMap::<K, V, A>::is_empty" [field 2 6],
    .drop (.result 1), .returned (.op "Not" [.result 3])] ∧
  trace DraftMir.disable [] = some [
    locked 0 (member 1 1), unwrap 1 0, derefMut 2 (.result 1),
    .drop (.result 2), .store (.result 2)
      (.op "tree_store::page_store::base::PageTrackerPolicy::Ignore" []),
    .drop (.result 1), .call 5 "core::sync::atomic::Atomic::<bool>::store"
      [member 1 0, .lit 0, .op "core::sync::atomic::Ordering::Relaxed" []],
    .returned unit] ∧
  trace SaveMir.createSave [1] = some [
    locked 0 (member 1 5), unwrap 1 0,
    .call 2 "core::sync::atomic::Atomic::<bool>::load"
      [member 1 8, .op "core::sync::atomic::Ordering::Acquire" []],
    .branch (.result 2) 1, .drop (.result 1),
    err (.op "error::SavepointError::InvalidSavepoint" [])]

def Law :=
  Mark ∧
  trace DraftMir.point [] = some [
    .call 0 "core::borrow::Borrow::borrow" [.input 2],
    .call 1 DraftMir.get.path [member 1 2, .result 0],
    .drop (.input 2), .returned (.result 1)] ∧
  trace StageMir.ranged [] = some [
    .call 0 DraftMir.range.path [member 1 2, .input 2, .input 3],
    .call 1 "core::result::Result::<T, E>::map"
      [.result 0, .op StageMir.borrow.path [member 1 1]], .returned (.result 1)] ∧
  trace DraftMir.readTree [] = some [
    .call 0 StageMir.root.path [.input 1], cloned 1 (member 1 1),
    .call 2 "tree_store::page_store::page_manager::PageAllocator::resolver" [member 1 0],
    .call 3 TxReadMir.btree.path [.result 0,
      .op "tree_store::page_store::base::PageHint::None" [], .result 1, .result 2],
    .returned (.result 3)] ∧
  trace DraftMir.get [0] = some (start 0 ++ [
    .call 4 "tree_store::btree::Btree::<K, V>::get" [payload 1, .input 2],
    .drop (payload 1), .returned (.result 4)]) ∧
  trace DraftMir.get [1] = some (start 1 ++ [errorExit 5 1, .returned (.result 5)]) ∧
  trace DraftMir.range [0] = some (start 0 ++ [
    .call 4 "tree_store::btree::Btree::<K, V>::range_bounds"
      [payload 1, .input 2, .input 3], .drop (payload 1), .returned (.result 4)]) ∧
  trace DraftMir.range [1] = some (start 1 ++ [errorExit 5 1,
    .drop (.input 3), .drop (.input 2), .returned (.result 5)])

end MVCC.Isolation.DraftCode
