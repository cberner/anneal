-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import AllocationCode

namespace MVCC.OwnershipCode
open Flow OwnershipMir

def shards := Value.name "tree_store::page_store::page_manager::UNCOMMITTED_SHARDS"
def logBits :=
  Value.name "tree_store::page_store::page_manager::UNCOMMITTED_FILTER_BITS_LOG2"

def cast (v : Value) := Value.op "Cast(IntToInt)" [v]
def width := cast (.name "core::num::<impl usize>::BITS")

def makeRange (n : Value) := Value.op "core::ops::Range" [.lit 0, n]

def InitSet :=
  trace newSet [] = some [
    .check (.op "Lt" [logBits, .lit 64]) true,
    .check (.op "Eq" [width, .lit 0]) false,
    .call 2 "core::iter::Iterator::map" [makeRange shards,
      .op "tree_store::page_store::page_manager::UncommittedPages::new::{closure#0}" []],
    .call 3 "core::iter::Iterator::collect" [.result 2],
    .call 4 "core::iter::Iterator::map"
      [makeRange (.op "Div" [.op "Shl" [.lit 1, logBits], width]),
       .op "tree_store::page_store::page_manager::UncommittedPages::new::{closure#1}" []],
    .call 5 "core::iter::Iterator::collect" [.result 4],
    .returned (.op "tree_store::page_store::page_manager::UncommittedPages"
      [.result 3, .result 5])] ∧
  trace emptyShard [] = some [.call 0 "core::default::Default::default" [],
    .call 1 "sync::spin::Mutex::<T>::new" [.result 0],
    .returned (.op "tree_store::page_store::page_manager::UncommittedShard"
      [.result 1])] ∧
  trace emptyBit [] = some [
    .call 0 "core::sync::atomic::Atomic::<usize>::new" [.lit 0],
    .returned (.result 0)] ∧
  trace shard [] = some [.check (.op "Eq" [shards, .lit 0]) false,
    .call 1 "core::ops::Index::index"
      [member 1 0, .op "Rem" [cast (member 2 1), shards]], .returned (field 1 0)]

def fromInt (i : Nat) (v : Value) := Event.call i "core::convert::From::from" [v]

def pack (a b c : Value) :=
  Value.op "BitOr" [.op "BitOr" [a, .op "Shl" [b, .lit 20]], .op "Shl" [c, .lit 59]]

def mask (k i : Nat) := Value.op "BitAnd" [.lit k, .result i]
def shift := Value.op "SubWithOverflow" [.lit 64, logBits]

-- The ownership argument works for any deterministic bit function,
-- including a constant one. Check all three identity components feed
-- the production index. No collision-freedom assumption is needed.
def Index :=
  events flag [] [0, 1, 3, 5, 8, 9] = some [
    fromInt 0 (member 1 1), fromInt 1 (member 1 0), fromInt 3 (member 1 2),
    .call 5 "core::num::<impl u64>::wrapping_mul"
      [pack (.result 0) (.result 1) (.result 3), .lit 17380933483125451205],
    .call 8 "core::convert::TryFrom::try_from"
      [.op "Shr" [.result 5, .field shift 0]], unwrap 9 8,
    .returned (pair (.op "Div" [.result 9, width])
      (.op "Shl" [.lit 1, .op "Rem" [.result 9, width]]))] ∧
  events pageHash [] [0, 1, 3, 5] = some [
    fromInt 0 (member 1 1), fromInt 1 (member 1 0), fromInt 3 (member 1 2),
    .call 5 "core::hash::Hasher::write_u64"
      [.input 2, pack (mask 1048575 0) (mask 1048575 1) (mask 31 3)],
    .returned unit]

def array := Value.op "Cast(Transmute)" [.field (.field (member 1 1) 0) 0]

def bound := Event.check (.op "Lt" [field 0 0,
  .op "PtrMetadata" [.op "RawPtr(FakeForPtrMetadata)" [array]]]) true

def probe (miss : Nat) :=
  [Event.call 0 "tree_store::page_store::page_manager::UncommittedPages::filter_bit"
    [.input 2], bound,
   .call 2 "core::sync::atomic::Atomic::<usize>::load"
     [.index array (field 0 0), .op "core::sync::atomic::Ordering::Acquire" []],
   .branch (.op "Eq" [.op "BitAnd" [.result 2, field 0 1], .lit 0]) miss]

def shardAt (i : Nat) :=
  Event.call i "tree_store::page_store::page_manager::UncommittedPages::shard"
    [.input 1, .input 2]

def update :=
  [shardAt 8, locked 9 (.result 8), unwrap 10 9, derefMut 11 (.result 10),
   .call 12 "alloc::collections::BTreeSet::<T, A>::insert" [.result 11, .input 2],
   .branch (.result 12) 1, .drop (.result 10), .returned unit]

def SetPaths :=
  trace record [1, 1] = some (probe 1 ++ [bound,
    .call 5 "core::sync::atomic::Atomic::<usize>::fetch_or"
      [.index array (field 0 0), field 0 1,
       .op "core::sync::atomic::Ordering::AcqRel" []]] ++ update) ∧
  trace record [0, 1] = some (probe 0 ++ update) ∧
  trace contains [1] = some (probe 1 ++ [.returned (.lit 0)]) ∧
  trace contains [0] = some (probe 0 ++ [
    shardAt 5, locked 6 (.result 5), unwrap 7 6, deref 8 (.result 7),
    .call 9 "alloc::collections::BTreeSet::<T, A>::contains" [.result 8, .input 2],
    .drop (.result 7), .returned (.result 9)]) ∧
  trace forget [] = some [shardAt 0, locked 1 (.result 0), unwrap 2 1,
    derefMut 3 (.result 2),
    .call 4 "alloc::collections::BTreeSet::<T, A>::remove" [.result 3, .input 2],
    .drop (.result 2), .returned (.result 4)]

def equal (i : Nat) := Value.op "Eq" [member 1 i, member 2 i]

def Identity :=
  trace number [] = some [.returned (member 1 1)] ∧
  trace writableNumber [] = some [.returned (member 1 1)] ∧
  trace pageEq [0] = some [.branch (equal 0) 0, .returned (.lit 0)] ∧
  trace pageEq [1, 0] =
    some [.branch (equal 0) 1, .branch (equal 1) 0, .returned (.lit 0)] ∧
  trace pageEq [1, 1] =
    some [.branch (equal 0) 1, .branch (equal 1) 1, .returned (equal 2)]

def mul (a b : Value) := Value.op "MulWithOverflow" [a, b]
def add (a b : Value) := Value.op "AddWithOverflow" [a, b]
def low (v : Value) := Value.field v 0
def checked (v : Value) := Event.check (.field v 1) false

def regionCmp := Event.call 0 "core::cmp::Ord::cmp" [member 1 0, member 2 0]
def x := mul (member 1 1) (.result 6)
def y := mul (member 2 1) (.result 9)

def offsets :=
  [regionCmp, arm 0 0, .call 4 "core::convert::Into::into" [member 1 2],
   .call 6 "core::num::<impl u32>::pow" [.lit 2, .result 4], checked x,
   .call 8 "core::convert::Into::into" [member 2 2],
   .call 9 "core::num::<impl u32>::pow" [.lit 2, .result 8], checked y]

def compareOffset :=
  [Event.call 19 "core::cmp::Ord::cmp" [low x, low y], .returned (.result 19)]

-- The no_std BTreeSet orders by region and start. The equal-start
-- arm checks the order too. The physical invariant excludes calling
-- it on two different live allocations with a common start.
def Compare :=
  trace compare [255] = some
    [regionCmp, arm 0 255, .returned (.op "core::cmp::Ordering::Less" [])] ∧
  trace compare [1] = some
    [regionCmp, arm 0 1, .returned (.op "core::cmp::Ordering::Greater" [])] ∧
  trace compare [0, 1] = some (offsets ++
    [.branch (.op "Ne" [low x, low y]) 1] ++ compareOffset) ∧
  trace compare [0, 0, 1] = some (offsets ++
    [.branch (.op "Ne" [low x, low y]) 0, .branch (equal 2) 1] ++ compareOffset)

def size := mul (.op "Shl" [.lit 1, member 1 2]) (.result 1)
def indexBytes := mul (.result 0) (.result 1)
def inRegion := add (.input 4) (low indexBytes)
def regionBytes := mul (.result 9) (.input 3)
def base := add (.input 2) (low regionBytes)
def first := add (low base) (low inRegion)
def last := add (low first) (.result 13)

def extent (i : Nat) :=
  Event.call i "tree_store::page_store::base::PageNumber::page_size_bytes"
    [.input 1, .input 5]

def len := Value.op "SubWithOverflow" [field 7 1, field 7 0]

def Address :=
  trace pageSize [] = some [.check (.op "Lt" [member 1 2, .lit 64]) true,
    fromInt 1 (.input 2), checked size, .returned (low size)] ∧
  trace address [0] = some [
    fromInt 0 (member 1 1), extent 1, checked indexBytes, checked inRegion,
    .branch (.lit 0) 0, fromInt 9 (member 1 0),
    checked regionBytes, checked base, checked first, extent 13, checked last,
    .returned (.op "core::ops::Range" [low first, low last])] ∧
  trace AllocationMir.writeAccess [0, 0] = some [
    .call 0 "tree_store::page_store::page_manager::TransactionalMemory::check_page_order"
      [.input 2], tried 1 0, arm 1 0,
    .call 20 "core::convert::Into::into" [member 1 9],
    .call 7 "tree_store::page_store::base::PageNumber::address_range"
      [.input 2, .result 20, member 1 10, member 1 11, member 1 9],
    checked len, .call 9 "core::convert::TryInto::try_into" [low len], unwrap 10 9,
    deref 11 (member 1 1),
    .call 12 "tree_store::page_store::cached_file::PagedCachedFile::write"
      [.result 11, field 7 0, .result 10, .lit 0], tried 13 12, arm 13 0,
    .call 21 "core::default::Default::default" [],
    ok (.op "tree_store::page_store::base::PageMut" [payload 13, .input 2, .result 21])]

def Law := InitSet ∧ Index ∧ SetPaths ∧ Identity ∧ Compare ∧ Address

end MVCC.OwnershipCode
