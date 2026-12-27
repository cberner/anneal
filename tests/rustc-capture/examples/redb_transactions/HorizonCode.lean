-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Protocol
import HorizonMir
import CommitMir
import TableMir
import UnpersistedMir

namespace MVCC.ReclaimCode
open Flow

def next (i : Nat) (it : Value) :=
  Event.call i "core::iter::Iterator::next" [it]

def iterator (i : Nat) (x : Value) :=
  Event.call i "core::iter::IntoIterator::into_iter" [x]

def inc (i : Nat) (x : Value) :=
  Event.call i "transaction_tracker::TransactionId::next" [x]

def raw (i : Nat) (x : Value) :=
  Event.call i "transaction_tracker::TransactionId::raw_id" [x]

def mapOr (i : Nat) (option fallback : Value) (f : Body) :=
  Event.call i "core::option::Option::<T>::map_or"
    [option, fallback, .op f.path []]

def key (id page : Value) :=
  Value.op "transactions::TransactionIdWithPagination" [id, page]

def below (x : Value) := Value.op "core::ops::RangeTo" [x]
def fromKey (x : Value) := Value.op "core::ops::RangeFrom" [x]

def upper (i : Nat) := below (key (.result i) (.lit 0))

def data := Value.name "transactions::DATA_FREED_TABLE"
def system := Value.name "transactions::SYSTEM_FREED_TABLE"
def allocated := Value.name "transactions::DATA_ALLOCATED_TABLE"

def table (i : Nat) (tables name : Value) :=
  Event.call i "transactions::SystemNamespace::open_system_table" [tables, name]

def extractFrom (i : Nat) (t range : Value) (f : Body) :=
  Event.call i "transactions::SystemTable::<'s, K, V>::extract_from_if"
    [t, range, .op f.path []]

end MVCC.ReclaimCode

namespace MVCC.HorizonCode
open Flow ReclaimCode HorizonMir CommitMir

def guard := [locked 0 (member 1 0), unwrap 1 0, deref 2 (.result 1)]

def live := guard ++ [
  .call 3 "alloc::collections::BTreeMap::<K, V, A>::keys" [field 2 2]]

def first := [next 4 (.result 3),
  .call 5 "core::option::Option::<&T>::copied" [.result 4],
  .drop (.result 1), .returned (.result 5)]

def test := Event.call 11 "alloc::collections::BTreeMap::<K, V, A>::contains_key"
  [field 9 8, payload 6]

-- All keys refer to registrations with positive counts. In the secondary
-- scan the filter is the pending map, *not* the set of unprocessed ids.
def Tracker :=
  trace oldest [] = some (live ++ first) ∧
  trace active [0] = some [
    .call 0 "db::ConcurrencyMode::is_multi_process_writable" [member 1 4],
    .branch (.result 0) 0, ok (.input 2)] ∧
  trace oldPending [0] = some (live ++ [iterator 4 (.result 3),
    next 6 (.result 4), arm 6 0, .drop (.result 1), .returned nothing]) ∧
  trace oldPending [1, 1] = some (live ++ [
    iterator 4 (.result 3), next 6 (.result 4), arm 6 1, deref 9 (.result 1),
    test, .branch (.result 11) 1, .drop (.result 1),
    .returned (just (payload 6))]) ∧
  origins oldPending 0 6 [] [2, 11] = some [.result 1, .result 4] ∧
  turn oldPending 6 [1, 0] = some [
    next 6 (.input 11), arm 6 1, deref 9 (.input 2), test,
    .branch (.result 11) 0, .stopped 6] ∧
  turnOrigins oldPending 6 [1, 0] [2, 11] = some [.input 2, .input 11] ∧
  trace oldPending [1, 0, 1, 1] = some (live ++ [
    iterator 4 (.result 3), next 6 (.result 4), arm 6 1, deref 9 (.result 1),
    test, .branch (.result 11) 0, next 6 (.result 4), arm 6 1, deref 9 (.result 1),
    test, .branch (.result 11) 1, .drop (.result 1),
    .returned (just (payload 6))])

def Work :=
  trace oldWork [] = some (guard ++ [
    .call 3 "alloc::collections::BTreeSet::<T, A>::iter" [field 2 9]] ++ first) ∧
  trace pendingWork [] = some (guard ++ [
    .call 3 "alloc::collections::BTreeSet::<T, A>::contains"
      [field 2 9, .input 2], .drop (.result 1), .returned (.result 3)]) ∧
  trace markWork [1, 0] = some [locked 0 (member 1 0), unwrap 1 0,
    iterator 2 (.input 2), next 4 (.result 2), arm 4 1, derefMut 7 (.result 1),
    .call 9 "alloc::collections::BTreeSet::<T, A>::remove"
      [field 7 9, payload 4], next 4 (.result 2), arm 4 0, .drop (.result 2),
    .drop (.result 1), .returned unit]

def maximum := Value.name "core::num::<impl u64>::MAX"

def entry (i : Nat) (t k v : Value) :=
  Event.call i "transactions::WriteTransaction::write_allocated_pages_entry"
    [t, k, v]

-- The horizon passed to the epilogue comes from the same lookup as
-- the purge. The exclusions are staged deletions in this writer.
def Purge :=
  trace oldSave [] = some (guard ++ [
    .call 3 "alloc::collections::BTreeMap::<K, V, A>::iter" [field 2 6],
    .call 4 "core::iter::Iterator::find" [.result 3, .op exclude.path [.input 2]],
    .call 5 "core::option::Option::<T>::map" [.result 4, .op selectSave.path []],
    .drop (.result 1), .returned (.result 5)]) ∧
  trace exclude [] = some [
    .call 0 "alloc::collections::BTreeSet::<T, A>::contains"
      [member 1 0, member 2 0], .returned (.op "Not" [.result 0])] ∧
  trace selectSave [] =
    some [.returned (pair (member 2 0) (.field (member 2 1) 1))] ∧
  trace saveId [] = some [raw 0 (member 2 1), .returned (.result 0)] ∧
  trace saveTest [] = some [.returned (.lit 1)] ∧
  trace flushAllocations [0, 0, 0, 0, 0] = some [
    deref 0 (member 1 1), .call 1 UnpersistedMir.flushTracking.path [.result 0],
    locked 2 (member 1 6), unwrap 3 2, derefMut 4 (.result 3),
    table 5 (.result 4) allocated, tried 6 5, arm 6 0, iterator 65 (.result 1),
    next 13 (.result 65), arm 13 0, .drop (.result 65),
    entry 24 (payload 6) (member 1 4) (.input 2), tried 25 24, arm 25 0,
    locked 69 (member 1 16), unwrap 30 69, deref 31 (.result 30),
    .call 32 "transactions::SavepointTransactionState::pending_deleted_ids"
      [.result 31], .drop (.result 30), deref 34 (member 1 0),
    .call 35 oldSave.path [.result 34, .result 32],
    mapOr 36 (.result 35) maximum saveId, extractFrom 37 (payload 6)
      (upper 36) saveTest, tried 38 37, arm 38 0, iterator 40 (payload 38),
    next 44 (.result 40), arm 44 0, .drop (.result 40), .drop (.result 32),
    .drop (payload 6), .drop (.result 3), ok (.result 36)] ∧
  origins flushAllocations 0 13 [0] [10, 24] = some [payload 6, .result 65] ∧
  turn flushAllocations 13 [1, 0] = some [next 13 (.input 24), arm 13 1,
    iterator 15 (component 13 1), .call 17 "core::iter::Iterator::collect"
      [.result 15], entry 18 (.input 10) (component 13 0) (.result 17),
    tried 19 18, arm 19 0, .stopped 13] ∧
  turn flushAllocations 44 [1, 0] = some [next 44 (.input 91), arm 44 1,
    .call 46 "core::ops::Try::branch" [payload 44], arm 46 0,
    .drop (payload 46), .stopped 44]

def closure (b : Body) :=
  trace b [] = some [inc 0 (.input 2), .returned (.result 0)]

def Before :=
  closure durableNext ∧ closure volatileNext ∧
  slice durableCommit 0 39 [0, 0, 0, 0, 0] = some [
    deref 0 (member 1 1), .call 1 UnpersistedMir.flushData.path [.result 0],
    iterator 2 (.result 1), next 4 (.result 2), arm 4 0, .drop (.result 2),
    deref 14 (member 1 1),
    .call 15 "tree_store::page_store::page_manager::TransactionalMemory::header_hold"
      [.result 14, .input 4], tried 16 15, arm 16 0, deref 135 (member 1 1),
    deref 21 (member 1 0), .call 22 oldest.path [.result 21],
    deref 23 (payload 16), .call 24 active.path [.result 135, .result 22, .result 23],
    tried 25 24, arm 25 0, .drop (payload 16),
    mapOr 30 (payload 25) (member 1 4) durableNext,
    .call 31 TableMir.durableSweep.path [.input 1, .result 30], tried 32 31,
    arm 32 0, .call 137 flushAllocations.path [.input 1, .input 3],
    tried 37 137, arm 37 0, .stopped 39] ∧
  origins durableCommit 0 4 [] [11] = some [.result 2] ∧
  turn durableCommit 4 [1, 0] = some [next 4 (.input 11), arm 4 1,
    .call 7 TableMir.storeFor.path [.input 1, component 4 0, component 4 1],
    tried 9 7, arm 9 0, .stopped 4] ∧
  slice volatileCommit 0 5 [] = some [deref 0 (member 1 0),
    .call 1 oldPending.path [.result 0],
    mapOr 2 (.result 1) (member 1 4) volatileNext,
    .call 3 TableMir.volatileSweep.path [.input 1, .result 2],
    tried 4 3, .stopped 5]

def post := [inc 0 (member 1 4), deref 1 (member 1 0),
  .call 2 oldest.path [.result 1], mapOr 3 (.result 2) (.result 0) afterNext]

def clamp (n : Nat) : Event := .branch (.op "Ne" [.input 4, maximum]) n

def sweep (i : Nat) :=
  [locked 10 (member 1 6), unwrap 11 10, deref 12 (.result 11),
   .call 13 "transactions::SystemNamespace::system_freed_pages" [.result 12],
   derefMut 14 (.result 11), .call 15 TableMir.extract.path
     [.result 14, data, .result i,
      .op CommitMir.afterRelease.path [.lit 0, .input 1, .input 3]],
   tried 16 15, .stopped 17]

def After :=
  closure afterNext ∧
  slice epilogue 0 17 [0] = some (post ++ [clamp 0] ++ sweep 3) ∧
  slice epilogue 0 17 [1] = some (post ++ [clamp 1,
    .call 5 "transaction_tracker::TransactionId::new" [.input 4],
    inc 6 (.result 5), .call 7 "core::cmp::Ord::min" [.result 3, .result 6]]
    ++ sweep 7)

def Law := Tracker ∧ Work ∧ Purge ∧ Before ∧ After

end MVCC.HorizonCode
