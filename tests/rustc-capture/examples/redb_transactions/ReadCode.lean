-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TxReadMir
import Slots

namespace MVCC.ReadCode

open Flow TxReadMir

-- Result::branch preserves the selected pair. Field 3 of the chosen
-- TransactionHeader is the transaction ID, field 1 is its user root.
-- Follow the value even when the root is None.
def lockedState : List Event :=
  [.call 0 "tree_store::page_store::page_manager::TransactionalMemory::externally_writable"
     [.input 1],
   .branch (.result 0) 0, locked 4 (member 1 2), checkedLock 5 4, tried 6 5]

def SnapshotPaths :=
  trace snapshot [0, 0] = some (lockedState ++
    [arm 6 0, deref 16 (payload 6),
     .call 12 "tree_store::page_store::page_manager::InMemoryState::latest_slot"
       [.result 16],
     .drop (payload 6),
     ok (pair (.field (.result 12) 3) (.field (.result 12) 1))]) ∧
  trace snapshot [0, 1] = some (lockedState ++
    [arm 6 1, errorExit 10 6, .returned (.result 10)])

-- Decode the two origins in the actual return place. Refuse a different
-- field, receiver, tag or return shape, including a mixed-slot result.
def observe {Map} (h : Header Map) : Option (Snapshot Map) :=
  match (trace snapshot [0, 0]).bind List.getLast? with
  | some (.returned (.op "core::prelude::v1::Ok" [.op "tuple"
      [.field (.result 12) 3, .field (.result 12) 1]])) =>
    (load h).map Version.user
  | _ => none

def header : List Event :=
  [.call 0 "tree_store::page_store::page_manager::TransactionalMemory::lock_header_shared"
     [.input 2], tried 1 0]

def tracker :=
  header ++ [arm 1 0, locked 30 (member 1 0), checkedLock 7 30, tried 8 7]

def fetched :=
  tracker ++ [arm 8 0,
    .call 31 "tree_store::page_store::page_manager::TransactionalMemory::latest_committed_snapshot"
      [.input 2, payload 1], tried 13 31]

def pinned :=
  fetched ++ [arm 13 0, derefMut 32 (payload 8),
    .call 18 "transaction_tracker::State::add_active_transaction_lock_reference"
      [.result 32, .input 2, component 13 0, payload 1], tried 19 18]

def unlock : List Event := [.drop (payload 8), .drop (payload 1)]

-- The first drop is the tracker lock and the second is the header guard.
-- Check the entire prefix in each case. A reader cannot release either
-- guard and then acquire its reference.
def Registration :=
  trace registerRead [0, 0, 0, 0] =
    some (pinned ++ [arm 19 0] ++ unlock ++
      [ok (pair (component 13 0) (component 13 1))]) ∧
  trace registerRead [1] = some (header ++
    [arm 1 1, errorExit 5 1, .returned (.result 5)]) ∧
  trace registerRead [0, 1] = some (tracker ++
    [arm 8 1, errorExit 11 8, .drop (payload 1), .returned (.result 11)]) ∧
  trace registerRead [0, 0, 1] = some (fetched ++
    [arm 13 1, errorExit 16 13] ++ unlock ++ [.returned (.result 16)]) ∧
  trace registerRead [0, 0, 0, 1] = some (pinned ++
    [arm 19 1, errorExit 22 19] ++ unlock ++ [.returned (.result 22)])

-- Persistent savepoints count for reclamation but do not take an
-- active transaction lock. Subtract their count for this id before
-- deciding whether to acquire the first lock or release the last.
def referenceMap (i j k f : Nat) :=
  [Event.call i "alloc::collections::BTreeMap::<K, V, A>::get"
     [member 1 f, .input 2],
   .call j "core::option::Option::<&T>::copied" [.result i],
   .call k "core::option::Option::<T>::unwrap_or" [.result j, .lit 0]]

def activeLocks (total persistent : Nat) : Option Nat :=
  match trace activeCount [] with
  | some [.call 0 _ [.field (.input 1) 2, .input 2], _, _,
      .call 3 _ [.field (.input 1) 3, .input 2], _, _,
      .call 6 _ [.result 2, .result 5], _, .returned (.result 7)] =>
    if persistent ≤ total then some (total - persistent) else none
  | _ => none

def LockCount :=
  (∃ diagnostic, trace activeCount [] = some (referenceMap 0 1 2 2 ++
    referenceMap 3 4 5 3 ++ [
      .call 6 "core::num::<impl u64>::checked_sub" [.result 2, .result 5],
      .call 7 "core::option::Option::<T>::expect" [.result 6, .name diagnostic],
      .returned (.result 7)])) ∧
  (∀ n k, activeLocks (n + k) k = some n) ∧
  ∀ total k, total < k → activeLocks total k = none

def countChange (op : String) : List Event :=
  let pairVal := Value.op op [.result 1, .lit 1]
  [.check (.field pairVal 1) false, .store (.result 1) (.field pairVal 0)]

def countTest (i n bit : Nat) : Event :=
  .branch (.op "Eq" [.result i, .lit n]) bit

def increment : List Event :=
  [.call 0 "alloc::collections::BTreeMap::<K, V, A>::entry"
     [member 1 2, .input 3],
   .call 1 "alloc::collections::btree_map::Entry::<'a, K, V, A>::or_insert"
     [.result 0, .lit 0]] ++ countChange "AddWithOverflow" ++
  [.call 3 "transaction_tracker::State::active_transaction_lock_references"
     [.input 1, .input 3]]

def firstReference :=
  increment ++ [countTest 3 1 1,
    .call 5 "tree_store::page_store::page_manager::TransactionalMemory::lock_mp_transaction"
      [.input 2, .input 3, .input 4]]

def decrementCall (i : Nat) : Event :=
  .call i "transaction_tracker::State::decrement_reference_count"
    [.input 1, .input 3]

def decrease : List Event :=
  [.call 0 "alloc::collections::BTreeMap::<K, V, A>::get_mut"
     [member 1 2, .input 2],
   .call 1 "core::option::Option::<T>::unwrap" [.result 0]] ++
  countChange "SubWithOverflow"

def removeReference : List Event :=
  [decrementCall 0,
   .call 1 "transaction_tracker::State::active_transaction_lock_references"
     [.input 1, .input 3]]

def ReferencePaths :=
  trace addRef [0] = some (increment ++ [countTest 3 1 0, ok (.op "tuple" [])]) ∧
  trace addRef [1, 0] =
    some (firstReference ++ [arm 5 0, ok (.op "tuple" [])]) ∧
  trace addRef [1, 1] =
    some (firstReference ++ [arm 5 1, decrementCall 7, err (payload 5)]) ∧
  trace decrement [0] = some (decrease ++ [countTest 1 0 0, .returned unit]) ∧
  trace decrement [1] = some (decrease ++ [countTest 1 0 1,
    .call 4 "alloc::collections::BTreeMap::<K, V, A>::remove"
      [member 1 2, .input 2], .returned unit]) ∧
  trace removeRef [0] =
    some (removeReference ++ [countTest 1 0 0, .returned unit]) ∧
  trace removeRef [1] = some (removeReference ++ [countTest 1 0 1,
    .call 3 "transaction_tracker::State::release_active_transaction_lock"
      [.input 2, .input 3], .returned unit])

-- Interpret the checked stores to *entry and the compensating decrement.
-- The path judgments above check the BTreeMap keys, projections, overflow
-- assertions and the conditions for removing a zero-count key.
def previous : Nat → Option Nat
  | 0 => none
  | n + 1 => some n

-- Separate the instruction from its effect on the count. The
-- registration and final drop use the same offset law.
inductive Change where
  | increment | decrement | stable

def change : Event → Change
  | .store (.result 1)
      (.field (.op "AddWithOverflow" [.result 1, .lit 1]) 0) => .increment
  | .store (.result 1)
      (.field (.op "SubWithOverflow" [.result 1, .lit 1]) 0) => .decrement
  | .call _ "transaction_tracker::State::decrement_reference_count" _ => .decrement
  | _ => .stable

def effect (n : Nat) (e : Event) : Option Nat :=
  match change e with
  | .increment => some (n + 1)
  | .decrement => previous n
  | .stable => some n

def update (n : Nat) (b : Body) (path : List Nat) : Option Nat :=
  (trace b path).bind fun events =>
    events.foldl (fun acc event => acc.bind fun m => effect m event) (some n)

def Counter :=
  ∀ n, update n addRef [0] = some (n + 1) ∧
    update n addRef [1, 0] = some (n + 1) ∧ update n addRef [1, 1] = some n ∧
    update (n + 1) decrement [if n = 0 then 1 else 0] = some n ∧
    update (n + 1) removeRef [0] = some n ∧
    update (n + 1) removeRef [1] = some n

def beginCalls : List Event :=
  [cloned 0 (member 1 1), .call 1 "db::TransactionGuard::allocate_read"
    [.result 0, member 1 0], tried 2 1]

def allocateCalls : List Event :=
  [deref 0 (.input 1), deref 1 (.input 2),
   .call 2 "transaction_tracker::TransactionTracker::register_read_transaction"
     [.result 0, .result 1], tried 3 2]

def GuardPaths :=
  trace beginRead [0] = some (beginCalls ++
    [arm 2 0, .call 11 "db::Database::get_memory" [.input 1],
     .call 8 "transactions::ReadTransaction::new"
       [.result 11, component 2 0, component 2 1], .returned (.result 8)]) ∧
  trace getMemory [] = some [cloned 0 (member 1 0), .returned (.result 0)] ∧
  trace beginRead [1] = some (beginCalls ++
    [arm 2 1, errorExit 6 2, .returned (.result 6)]) ∧
  trace allocateRead [0] = some (allocateCalls ++
    [arm 3 0, .call 11 "db::TransactionGuard::new_read"
       [component 3 0, .input 1, .input 2],
     ok (pair (.result 11) (component 3 1))]) ∧
  trace allocateRead [1] = some (allocateCalls ++
    [arm 3 1, errorExit 7 3, .drop (.input 1), .returned (.result 7)]) ∧
  trace newRead [] = some [cloned 0 (.input 3),
    .returned (.op "db::TransactionGuard::Read"
      [.input 2, .input 1, just (.result 0)])] ∧
  trace guardDrop [0, 1] = some
    [.branch (.tag (.input 1)) 0, .branch (.tag (member 1 2)) 1,
     deref 5 (member 1 0), deref 6 (.field (member 1 2) 0),
     .call 7 "transaction_tracker::TransactionTracker::deallocate_read_transaction"
       [.result 5, .result 6, member 1 1], .returned unit] ∧
  trace deallocate [] = some [locked 0 (member 1 0),
    .call 1 "core::result::Result::<T, E>::unwrap" [.result 0],
    derefMut 2 (.result 1),
    .call 3 "transaction_tracker::State::remove_active_transaction_lock_reference"
      [.result 2, .input 2, .input 3], .drop (.result 1), .returned unit]

def Law := SnapshotPaths ∧ Registration ∧ ReferencePaths ∧ GuardPaths ∧ Counter ∧ LockCount

end MVCC.ReadCode
