-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableCode
import BuddyMir

namespace MVCC.TrackingCode
open Flow ReclaimCode UnpersistedMir

def setRemove (i : Nat) (s : Value) :=
  Event.call i "alloc::collections::BTreeSet::<T, A>::remove" [s, .input 2]

def mapRemove (i : Nat) (s k : Value) :=
  Event.call i "alloc::collections::BTreeMap::<K, V, A>::remove" [s, k]

def insert (i : Nat) (s k v : Value) :=
  Event.call i "alloc::collections::BTreeMap::<K, V, A>::insert" [s, k, v]

def clearMap (i k : Nat) :=
  Event.call i "alloc::collections::BTreeMap::<K, V, A>::clear" [Flow.member 1 k]

def entry (i j k : Nat) := [
  Event.call i "alloc::collections::BTreeMap::<K, V, A>::entry"
    [Flow.member 1 k, .input 2],
  .call j "alloc::collections::btree_map::Entry::<'a, K, V, A>::or_default"
    [.result i]]

def lockedState := [locked 0 (Flow.member 1 0), unwrap 1 0]
def read := lockedState ++ [deref 2 (.result 1)]
def modify := lockedState ++ [derefMut 2 (.result 1)]

def wrapper (b : Body) (guard : List Event) (op : Event) (ret : Value) :=
  trace b [] = some (guard ++ [op, .drop (.result 1), .returned ret])

def Wrapped :=
  wrapper trackPages modify (.call 3 track.path [.result 2, .input 2, .input 3])
    unit ∧
  wrapper flushTracking modify (.call 3 takeTracking.path [.result 2])
    (.result 3) ∧
  wrapper post modify (ReclaimCode.extend 3 (field 2 4) (.input 2)) unit ∧
  wrapper takePost modify (.call 3 "core::mem::take" [field 2 4]) (.result 3) ∧
  wrapper laterPages read (.call 3 later.path [.result 2, .input 2]) (.result 3) ∧
  wrapper UnpersistedMir.member read (.call 3 contains.path [.result 2, .input 2])
    (.result 3) ∧
  wrapper enqueue modify (.call 3 recordData.path [.result 2, .input 2, .input 3])
    unit ∧
  wrapper flushData modify (.call 3 takeData.path [.result 2]) (.result 3) ∧
  wrapper purge modify (.call 3 dropAfter.path [.result 2, .input 2]) unit

def owned := Flow.member 1 0
def byId := Flow.member 1 1
def byPage := Flow.member 1 2
def pending := Flow.member 1 3
def systemOnly := Flow.member 1 4

def Inventory :=
  trace empty [] = some [
    .call 0 "alloc::collections::BTreeSet::<T, A>::clear" [owned],
    .call 1 "tree_store::page_store::fast_hash::Shrink::shrink" [owned],
    clearMap 2 1, clearMap 3 2, clearMap 4 3,
    .call 5 "alloc::collections::BTreeSet::<T, A>::clear" [systemOnly],
    .returned unit] ∧
  trace contains [] = some [
    .call 0 "alloc::collections::BTreeSet::<T, A>::contains" [owned, .input 2],
    .returned (.result 0)] ∧
  trace UnpersistedMir.extend [] =
    some [ReclaimCode.extend 0 owned (.input 2), .returned unit] ∧
  trace track [1, 1, 0, 0, 0] = some (entry 0 1 1 ++ [
    iterator 2 (.input 3), next 4 (.result 2), arm 4 1,
    .call 7 "alloc::collections::BTreeSet::<T, A>::insert" [.result 1, payload 4],
    .branch (.result 7) 1, insert 10 byPage (payload 4) (.input 2),
    .branch (.lit 0) 0, next 4 (.result 2), arm 4 0, .drop (.result 2),
    .call 22 "alloc::collections::BTreeSet::<T, A>::is_empty" [.result 1],
    .branch (.result 22) 0, .returned unit]) ∧
  trace takeTracking [] = some [clearMap 0 2, .call 1 "core::mem::take" [byId],
    .returned (.result 1)] ∧
  trace later [] = some [inc 0 (.input 2),
    .call 1 "alloc::collections::BTreeMap::<K, V, A>::range"
      [byId, fromKey (.result 0)],
    .call 2 "core::iter::Iterator::flat_map" [.result 1, .op laterItems.path []],
    .call 3 "core::iter::Iterator::collect" [.result 2], .returned (.result 3)] ∧
  trace laterItems [] = some [
    .call 0 "alloc::collections::BTreeSet::<T, A>::iter" [Flow.member 2 1],
    .call 1 "core::iter::Iterator::copied" [.result 0], .returned (.result 1)]

def request := modify ++ [.call 3 take.path [.result 2, .input 2]]

def got := [setRemove 0 owned, .branch (.result 0) 1, setRemove 2 systemOnly,
  mapRemove 4 byPage (.input 2)]

def tracked := got ++ [arm 4 1,
  .call 6 "alloc::collections::BTreeMap::<K, V, A>::get_mut" [byId, payload 4],
  .call 7 "core::option::Option::<T>::expect" [.result 6,
    .name "\"allocation_txn points to a missing entry\""],
  setRemove 8 (.result 7), .branch (.lit 0) 0,
  .call 14 "alloc::collections::BTreeSet::<T, A>::is_empty" [.result 7]]

def Claim :=
  trace UnpersistedMir.tryFree [0] = some (request ++ [.branch (.result 3) 0,
    .drop (.result 1), .returned (.lit 0)]) ∧
  trace UnpersistedMir.tryFree [1] = some (request ++ [.branch (.result 3) 1,
    .drop (.result 1),
    .call 6 BuddyMir.releaseHelper.path [.input 1, .input 2, .input 3],
    .returned (.lit 1)]) ∧
  trace take [0] = some [setRemove 0 owned, .branch (.result 0) 0,
    .returned (.lit 0)] ∧
  trace take [1, 0] = some (got ++ [arm 4 0, .returned (.lit 1)]) ∧
  trace take [1, 1, 0, 0] =
    some (tracked ++ [.branch (.result 14) 0, .returned (.lit 1)]) ∧
  trace take [1, 1, 0, 1] = some (tracked ++ [.branch (.result 14) 1,
    mapRemove 16 byId (payload 4), .drop (.result 16), .returned (.lit 1)])

def ge := Event.call 0 "core::cmp::PartialOrd::ge" [.input 2, .input 3]

def Data :=
  trace recordData [0, 0] = some ([isEmpty 0 (.input 3), .branch (.result 0) 0]
    ++ entry 3 4 3 ++ [ReclaimCode.extend 5 (.result 4) (.input 3),
      .branch (.lit 0) 0, .returned unit]) ∧
  trace recordData [1, 1] = some [isEmpty 0 (.input 3), .branch (.result 0) 1,
    .branch (.lit 1) 1, .drop (.input 3), .returned unit] ∧
  trace rangeData [0] = some [ge, .branch (.result 0) 0,
    .call 3 "alloc::collections::BTreeMap::<K, V, A>::range"
      [pending, interval (.input 2) (.input 3)],
    .call 4 "core::iter::Iterator::map" [.result 3, .op copyData.path []],
    .call 5 "core::iter::Iterator::collect" [.result 4], .returned (.result 5)] ∧
  trace rangeData [1] = some [ge, .branch (.result 0) 1, vec 2,
    .returned (.result 2)] ∧
  trace copyData [] = some [cloned 0 (Flow.member 2 1),
    .returned (pair (Flow.member 2 0) (.result 0))] ∧
  trace takeData [] = some [.call 0 "core::mem::take" [pending],
    .returned (.result 0)] ∧
  trace dropAfter [] = some [inc 0 (.input 2),
    .call 1 "alloc::collections::BTreeMap::<K, V, A>::split_off"
      [pending, .result 0], .drop (.result 1), .returned unit]

-- A copy of the record leaves the lock before the callback. The
-- callback can therefore remove its allocation records in the same
-- shared state before replacing the corresponding freed-page vector.
def Process :=
  trace process [1, 0] = some (read ++ [
    .call 3 rangeData.path [.result 2, .input 2, .input 3], .drop (.result 1),
    length 5 (.result 3), .call 6 "alloc::vec::Vec::<T>::with_capacity"
      [.result 5], iterator 7 (.result 3), next 9 (.result 7), arm 9 1,
    iterator 12 (component 9 1), .call 14 "core::iter::Iterator::filter"
      [.result 12, .op keep.path [.input 4]],
    .call 15 "core::iter::Iterator::collect" [.result 14],
    locked 16 (Flow.member 1 0), unwrap 17 16, derefMut 18 (.result 17),
    .call 19 replaceData.path [.result 18, component 9 0, .result 15],
    .drop (.result 17), push 21 (.result 6) (component 9 0),
    next 9 (.result 7), arm 9 0, .drop (.result 7), .drop (.input 4),
    .returned (.result 6)]) ∧
  trace keep [] = some [
    .call 0 "core::ops::FnMut::call_mut"
      [Flow.member 1 0, .op "tuple" [.input 2]],
    .returned (.op "Not" [.result 0])] ∧
  trace replaceData [0, 0] = some [isEmpty 0 (.input 3), .branch (.result 0) 0,
    insert 5 pending (.input 2) (.input 3), .drop (.result 5),
    .branch (.lit 0) 0, .returned unit] ∧
  trace replaceData [1, 1] = some [isEmpty 0 (.input 3), .branch (.result 0) 1,
    mapRemove 2 pending (.input 2), .drop (.result 2), .branch (.lit 1) 1,
    .drop (.input 3), .returned unit]

def Law := Wrapped ∧ Inventory ∧ Claim ∧ Data ∧ Process

end MVCC.TrackingCode
