-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HorizonCode
import Slots
import AllocationMir

namespace MVCC.ReclaimCode
open Flow

def push (i : Nat) (vec x : Value) :=
  Event.call i "alloc::vec::Vec::<T, A>::push" [vec, x]

def vec (i : Nat) := Event.call i "alloc::vec::Vec::<T>::new" []

def length (i : Nat) (x : Value) :=
  Event.call i "alloc::vec::Vec::<T, A>::len" [x]

def isEmpty (i : Nat) (x : Value) :=
  Event.call i "alloc::vec::Vec::<T, A>::is_empty" [x]

def extend (i : Nat) (x y : Value) :=
  Event.call i "core::iter::Extend::extend" [x, y]

def value (i : Nat) (x : Value) :=
  Event.call i "tree_store::btree_base::AccessGuard::<'a, V>::value" [x]

def pages (i j : Nat) :=
  Event.call i "transactions::PageList::<'a>::pages" [.result j]

def newId (i : Nat) (x : Value) :=
  Event.call i "transaction_tracker::TransactionId::new" [x]

def trackNone (i : Nat) :=
  Event.call i "tree_store::page_store::base::PageTracker::ignore" []

def free (i : Nat) (a p : Value) (j : Nat) :=
  Event.call i AllocationMir.free.path [a, p, .result j]

def tryFree (i : Nat) (m p : Value) (j : Nat) :=
  Event.call i UnpersistedMir.tryFree.path [m, p, .result j]

def tryPayload (i j : Nat) :=
  Event.call i "core::ops::Try::branch" [payload j]

def listSize (i : Nat) (n : Value) :=
  Event.call i "transactions::PageList::<'a>::required_bytes" [n]

def reserve (i : Nat) (t k : Value) (j : Nat) :=
  Event.call i "transactions::SystemTable::<'_, K, V>::insert_reserve"
    [t, k, .result j]

def asMut (i : Nat) (x : Value) :=
  Event.call i "core::convert::AsMut::as_mut" [x]

def back (i j k : Nat) :=
  Event.call i "tree_store::table_tree::PageListMut::push_back"
    [.result j, payload k]

def interval (lo hi : Value) := Value.op "core::ops::Range" [lo, hi]

def keys (lo hi : Nat) :=
  interval (key (.result lo) (.lit 0)) (key (.result hi) (.lit 0))

def range (i : Nat) (t r : Value) :=
  Event.call i "transactions::SystemTable::<'s, K, V>::range" [t, r]

def add (x : Value) := Value.op "AddWithOverflow" [x, .lit 1]

end MVCC.ReclaimCode

namespace MVCC.TableCode
open Flow ReclaimCode TableMir HorizonMir

-- With well-formed 16-byte keys, the two fixed-width little-endian
-- conversions are inverses. Rust Ordering::Less has discriminant -1
-- represented by 255 on this switch.
def zeros := Value.op "Repeat(16)" [.lit 0]

def copy (i dst src : Nat) :=
  Event.call i "core::slice::<impl [T]>::copy_from_slice" [.result dst,
    .op "Cast(PointerCoercion(Unsize, Implicit))" [.result src]]

def prefixCmp := [
  Event.call 0 "types::Value::from_bytes" [.input 1],
  .call 1 "types::Value::from_bytes" [.input 2],
  .call 2 "core::cmp::Ord::cmp" [field 0 0, field 1 0]]

def Keys :=
  trace keyBytes [] = some [
    .call 0 "core::mem::size_of" [],
    .call 1 "core::ops::IndexMut::index_mut" [zeros, below (.result 0)],
    .call 2 "core::num::<impl u64>::to_le_bytes" [member 1 0], copy 3 1 2,
    .call 4 "core::mem::size_of" [],
    .call 5 "core::ops::IndexMut::index_mut" [zeros, fromKey (.result 4)],
    .call 6 "core::num::<impl u64>::to_le_bytes" [member 1 1], copy 7 5 6,
    .returned zeros] ∧
  trace keyParts [] = some [
    .call 0 "core::mem::size_of" [],
    .call 1 "core::ops::Index::index" [.input 1, below (.result 0)],
    .call 2 "core::convert::TryInto::try_into" [.result 1], unwrap 3 2,
    .call 4 "core::num::<impl u64>::from_le_bytes" [.result 3],
    .call 5 "core::mem::size_of" [],
    .call 6 "core::ops::Index::index" [.input 1, fromKey (.result 5)],
    .call 7 "core::convert::TryInto::try_into" [.result 6], unwrap 8 7,
    .call 9 "core::num::<impl u64>::from_le_bytes" [.result 8],
    .returned (key (.result 4) (.result 9))] ∧
  trace compareKey [255] = some (prefixCmp ++ [arm 2 255,
    .returned (.op "core::cmp::Ordering::Less" [])]) ∧
  trace compareKey [1] = some (prefixCmp ++ [arm 2 1,
    .returned (.op "core::cmp::Ordering::Greater" [])]) ∧
  trace compareKey [0] = some (prefixCmp ++ [arm 2 0,
    .call 6 "core::cmp::Ord::cmp" [field 0 1, field 1 1],
    .returned (.result 6)])

def drainTable (i j : Nat) (name : Value) :=
  Event.call i extract.path [.result j, name, .input 2,
    .op durableRelease.path [member 1 1, .result 2]]

def release (fieldNo : Nat) := [Event.branch (.lit 0) 0, trackNone 7,
  free 8 (member 1 fieldNo) (.input 2) 7, .drop (.result 7), .returned unit]

def Durable :=
  events durableSweep [1, 0, 0] [2, 4, 5, 6, 7, 8, 29, 14, 15, 17, 21, 22] =
    some [.call 2 "transactions::WriteTransaction::page_allocator" [.input 1],
      locked 4 (member 1 6), unwrap 5 4, derefMut 6 (.result 5),
      drainTable 7 6 data, tried 8 7, derefMut 29 (.result 5),
      drainTable 14 29 system, tried 15 14, extend 17 (payload 8) (payload 15),
      deref 21 (member 1 0), .call 22 markWork.path [.result 21, payload 8],
      returnedUnit] ∧
  trace durableRelease [0] = some (release 1) ∧
  trace CommitMir.afterRelease [0] = some (.store (member 1 0) (.lit 1) :: release 2) ∧
  trace allEntries [] = some [.returned (.lit 1)]

def openCheck := [Event.call 0 "transactions::SystemNamespace::get_system_table_root"
  [.input 1, .input 2], tried 1 0, arm 1 0,
  .call 4 "core::option::Option::<T>::is_none" [payload 1]]

def row := [next 22 (.input 48), arm 22 1, tryPayload 24 22, arm 24 0,
  value 71 (component 24 0), newId 30 (field 71 0), deref 31 (.input 33),
  .call 32 "core::slice::<impl [T]>::last" [.result 31],
  .call 33 "core::option::Option::<&T>::copied" [.result 32],
  .call 34 "core::cmp::PartialEq::ne" [.result 33, just (.result 30)]]

def visit := [value 39 (component 24 1), pages 40 39, tried 41 40, arm 41 0,
  iterator 43 (payload 41), .stopped 47]

-- The deduplication check applies to the ids reported as processed.
-- Both a first and a subsequent page list run the callback loop.
def Extract :=
  trace extract [0, 1] = some (openCheck ++ [.branch (.result 4) 1, vec 65,
    .drop (.input 4), ok (.result 65)]) ∧
  trace extract [0, 0, 0, 0, 0] = some (openCheck ++ [.branch (.result 4) 0,
    table 67 (.input 1) (.input 2), tried 9 67, arm 9 0, raw 69 (.input 3),
    vec 14, extractFrom 15 (payload 9) (upper 69) allEntries, tried 16 15,
    arm 16 0, iterator 18 (payload 16), next 22 (.result 18), arm 22 0,
    .drop (.result 18), .drop (payload 9), .drop (.input 4), ok (.result 14)]) ∧
  origins extract 0 22 [0, 0, 0, 0] [33, 48] = some [.result 14, .result 18] ∧
  slice extract 22 47 [1, 0, 1, 0] = some (row ++
    [.branch (.result 34) 1, push 36 (.input 33) (.result 30)] ++ visit) ∧
  slice extract 22 47 [1, 0, 0, 0] =
    some (row ++ [.branch (.result 34) 0] ++ visit) ∧
  origins extract 22 47 [1, 0, 1, 0] [4, 33, 48, 57, 58, 97] =
    some [.input 4, .input 33, .input 48, component 24 0, component 24 1, .result 43] ∧
  origins extract 22 47 [1, 0, 0, 0] [4, 33, 48, 57, 58, 97] =
    some [.input 4, .input 33, .input 48, component 24 0, component 24 1, .result 43] ∧
  turnOrigins extract 47 [1] [4, 33, 48, 57, 58, 97] =
    some [.input 4, .input 33, .input 48, .input 57, .input 58, .input 97] ∧
  origins extract 47 22 [0] [4, 33, 48] = some [.input 4, .input 33, .input 48] ∧
  turn extract 47 [1] = some [next 47 (.input 97), arm 47 1,
    .call 49 "core::ops::FnMut::call_mut" [.input 4, .op "tuple" [payload 47]],
    .stopped 47] ∧
  slice extract 47 22 [0] = some [next 47 (.input 97), arm 47 0,
    .drop (.input 58), .drop (.input 57), .stopped 22]

def Deferred :=
  events volatileSweep [1, 0, 1, 0] [2, 4, 5, 6, 7, 8, 9, 12, 26, 17, 19, 21] =
    some [deref 2 (member 1 0), .call 4 oldWork.path [.result 2],
      .call 5 "core::option::Option::<T>::unwrap_or" [.result 4, .input 2],
      deref 6 (member 1 1), .call 7 UnpersistedMir.process.path
        [.result 6, .result 5, .input 2, .op volatileRelease.path [member 1 1]],
      .call 8 systemSweep.path [.input 1, .input 2, system], tried 9 8,
      extend 12 (.result 7) (payload 9), iterator 26 (.result 7),
      next 17 (.result 26), deref 19 (member 1 0),
      .call 21 markWork.path [.result 19, .op "array" [payload 17]],
      next 17 (.result 26), returnedUnit] ∧
  trace volatileRelease [] = some [deref 0 (member 1 0), trackNone 1,
    tryFree 2 (.result 0) (.input 2) 1, .drop (.result 1),
    .returned (.result 2)] ∧
  trace systemStart [] = some [raw 0 (.input 2), .returned (.result 0)] ∧
  slice systemSweep 0 23 [0, 0] = some [vec 0, locked 1 (member 1 6),
    unwrap 2 1, raw 3 (.input 2), deref 4 (member 1 0),
    .call 5 oldWork.path [.result 4], raw 6 (.input 2),
    mapOr 7 (.result 5) (.result 6) systemStart, derefMut 8 (.result 2),
    table 9 (.result 8) (.input 3), tried 10 9, arm 10 0, vec 134,
    range 16 (payload 10) (keys 7 3), tried 17 16, arm 17 0,
    iterator 19 (payload 17), .stopped 23] ∧
  origins systemSweep 0 23 [0, 0] [1, 4, 5, 21, 33, 48] =
    some [.input 1, .result 0, .result 2, payload 10, .result 134, .result 19]

def work := [next 23 (.input 48), arm 23 1, tryPayload 25 23, arm 25 0,
  .drop (component 25 1), value 137 (component 25 0),
  newId 31 (field 137 0), deref 32 (member 1 0),
  .call 33 pendingWork.path [.result 32, .result 31]]

def more := work ++ [.branch (.result 33) 1, deref 35 (.input 33),
  .call 36 "core::slice::<impl [T]>::last" [.result 35],
  .call 37 "core::option::Option::<&T>::copied" [.result 36],
  .call 38 "core::cmp::PartialEq::ne" [.result 37, just (.result 31)]]

def finish := [Event.drop (component 25 0), .stopped 23]

def scanning := [1, 4, 5, 21, 33, 48]

def Scan :=
  turnOrigins systemSweep 23 [1, 0, 0] scanning = some (scanning.map Value.input) ∧
  turnOrigins systemSweep 23 [1, 0, 1, 0] scanning = some (scanning.map Value.input) ∧
  turnOrigins systemSweep 23 [1, 0, 1, 1] scanning = some (scanning.map Value.input) ∧
  turn systemSweep 23 [1, 0, 0] =
    some (work ++ [.branch (.result 33) 0] ++ finish) ∧
  turn systemSweep 23 [1, 0, 1, 0] =
    some (more ++ [.branch (.result 38) 0] ++ finish) ∧
  turn systemSweep 23 [1, 0, 1, 1] = some (more ++
    [.branch (.result 38) 1, push 40 (.input 33) (.result 31)] ++ finish) ∧
  slice systemSweep 23 49 [0] = some [next 23 (.input 48), arm 23 0,
    .drop (.input 48), iterator 139 (.input 33), .stopped 49] ∧
  slice systemSweep 49 71 [1, 0, 1, 0] = some [
    next 49 (.input 91), arm 49 1, raw 51 (payload 49),
    .call 54 "transactions::SystemTable::<'s, K, V>::get"
      [.input 21, key (.result 51) (.lit 0)], tried 55 54, arm 55 0,
    .branch (.tag (payload 55)) 1, value 143 (component 55 0),
    pages 62 143, tried 63 62, arm 63 0,
    .call 144 "core::iter::ExactSizeIterator::len" [payload 63],
    vec 68, iterator 69 (payload 63), .stopped 71] ∧
  origins systemSweep 23 49 [0] [1, 4, 5, 21, 91] =
    some [.input 1, .input 4, .input 5, .input 21, .result 139] ∧
  origins systemSweep 54 49 [0, 0] [1, 4, 5, 21, 91] =
    some [.input 1, .input 4, .input 5, .input 21, .input 91] ∧
  resume systemSweep none (.next 49 .input [0] id) = some [
    next 49 (.input 91), arm 49 0, .drop (.input 91), .drop (.input 21),
    .drop (.input 5), ok (.input 4)] ∧
  slice systemSweep 54 49 [0, 0] = some [
    .call 54 "transactions::SystemTable::<'s, K, V>::get"
      [.input 21, .input 99], tried 55 54, arm 55 0, .branch (.tag (payload 55)) 0,
    push 142 (.input 4) (.input 98), .stopped 49]

def claim := [next 71 (.input 133), arm 71 1, deref 73 (member 1 1),
  trackNone 75, tryFree 76 (.result 73) (payload 71) 75]

def done := [next 71 (.input 133), arm 71 0, length 74 (.input 129)]

def changed := done ++ [.branch (.op "Ne" [.result 74, .input 127]) 1,
  drop 85 (.input 104), isEmpty 86 (.input 129)]

def bumpPage :=
  let sum := add (member 99 1)
  [Event.check (.field sum 1) false, .store (member 99 1) (.field sum 0)]

-- The loop carries the table, its lock, the candidate and processed
-- vectors, and the current key into each lookup. Stores to the key's
-- pagination field are checked separately above.
def active := [1, 4, 5, 21, 91, 98, 99]

-- Local 206 owns the entry guard. Local 205 owns the vector. Both
-- start set on every row and survive each free_if_unpersisted call.
def owned := active ++ [104, 127, 129, 133, 205, 206]

def rowState :=
  [component 55 0, .result 144, .result 68, .result 69, .lit 1, .lit 1]

def Carry :=
  origins systemSweep 49 71 [1, 0, 1, 0] owned =
    some ([.input 1, .input 4, .input 5, .input 21, .input 91,
      payload 49, key (.result 51) (.lit 0)] ++ rowState) ∧
  origins systemSweep 54 71 [0, 1, 0] owned =
    some (active.map Value.input ++ rowState) ∧
  turnOrigins systemSweep 71 [1, 0] owned = some (owned.map Value.input) ∧
  turnOrigins systemSweep 71 [1, 1] owned = some (owned.map Value.input)

def stepKey (start : Nat) (ds : List Nat) :=
  origins systemSweep start 54 ds active = some (active.map Value.input)

-- An unchanged row leaves both owners to be dropped after advancing.
-- Removal explicitly dropped the guard, so only the vector remains.
def Keep :=
  slice systemSweep 71 54 [0, 0, 1, 1] =
    some (done ++ [.branch (.op "Ne" [.result 74, .input 127]) 0] ++
      bumpPage ++ [.branch (.input 205) 1, .drop (.input 129),
        .branch (.input 206) 1, .drop (.input 104), .stopped 54]) ∧
  stepKey 71 [0, 0, 1, 1]

def Remove :=
  slice systemSweep 71 54 [0, 1, 1, 0, 1, 0] = some (changed ++ [
    .branch (.result 86) 1, .call 88 "transactions::SystemTable::<'s, K, V>::remove"
      [.input 21, .input 99], tried 89 88, arm 89 0, .drop (payload 89)] ++
      bumpPage ++ [.branch (.input 205) 1, .drop (.input 129),
        .branch (.lit 0) 0, .stopped 54]) ∧
  stepKey 71 [0, 1, 1, 0, 1, 0]

-- A replacement consumes the vector. Both drop flags are now clear.
-- Preserve the iterator and reservation across every push. The last
-- step drops these two owners instead of dropping their sources again.
def writing := active ++ [174, 187, 205, 206]

def fill : List Nat → Prop
  | [] =>
    slice systemSweep 104 54 [0, 0, 0] = some ([
      next 104 (.input 187), arm 104 0, .drop (.input 187), .drop (.input 174)] ++
      bumpPage ++ [.branch (.input 205) 0, .branch (.input 206) 0, .stopped 54]) ∧
    stepKey 104 [0, 0, 0]
  | _ :: rest =>
    turn systemSweep 104 [1] = some [next 104 (.input 187), arm 104 1,
      asMut 106 (.input 174), back 108 106 104, .stopped 104] ∧
    turnOrigins systemSweep 104 [1] writing = some (writing.map Value.input) ∧
    fill rest

def Replace (p : Nat) (ps : List Nat) :=
  slice systemSweep 71 104 [0, 1, 0, 0] = some (changed ++ [
    .branch (.result 86) 0, length 95 (.input 129), listSize 96 (.result 95),
    reserve 97 (.input 21) (.input 99) 96, tried 98 97, arm 98 0,
    iterator 146 (.input 129), .stopped 104]) ∧
  origins systemSweep 71 104 [0, 1, 0, 0] writing =
    some (active.map Value.input ++ [payload 98, .result 146, .lit 0, .lit 0]) ∧
  fill (p :: ps)

-- Interpret a successful claim as removal and recover the replacement
-- list from the push receivers. Compare the two actual lengths before
-- testing emptiness. Only a nonempty replacement can enter fill.
def keepPage (freed : Bool) : Option Bool :=
  match turn systemSweep 71 [1, Slots.bit freed] with
  | some [_, _, _, _, _, .branch (.result 76) 1, .drop _, .stopped 71] =>
    some false
  | some [_, _, _, _, _, .branch (.result 76) 0, .drop _,
      .call 80 _ [.input 129, .field (.result 71) 0], .stopped 71] => some true
  | _ => none

def survivors (freed : Nat → Bool) : List Nat → Option (List Nat)
  | [] => some []
  | p :: ps => (keepPage (freed p)).bind fun keep =>
    (survivors freed ps).map fun rest => if keep then p :: rest else rest

def Complete (pages kept : List Nat) :=
  if kept.length = pages.length then Keep
  else match kept with
    | [] => Remove
    | p :: ps => Replace p ps

def Rewrite :=
  Carry ∧
  turn systemSweep 71 [1, 1] = some (claim ++ [.branch (.result 76) 1,
    .drop (.result 75), .stopped 71]) ∧
  turn systemSweep 71 [1, 0] = some (claim ++ [.branch (.result 76) 0,
    .drop (.result 75), push 80 (.input 129) (payload 71), .stopped 71]) ∧
  ∀ (pages : List Nat) (freed : Nat → Bool),
    let kept := pages.filter fun p => !freed p
    survivors freed pages = some kept ∧ Complete pages kept

def Law := Keys ∧ Durable ∧ Extract ∧ Deferred ∧ Scan ∧ Rewrite

end MVCC.TableCode
