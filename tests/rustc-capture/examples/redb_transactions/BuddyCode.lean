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
import OwnershipCode

namespace MVCC.BuddyCode
open Flow ReclaimCode BuddyMir

def mul (x y : Value) := Value.op "MulWithOverflow" [x, y]
def sub (x y : Value) := Value.op "SubWithOverflow" [x, y]
def checked (x : Value) := Event.check (.field x 1) false
def val (x : Value) := Value.field x 0

def call (i k : Nat) (p : Value) :=
  Event.call i OwnershipMir.address.path
    [p, .result k, member 1 10, member 1 11, member 1 9]

def difference (i : Nat) := sub (field i 1) (field i 0)

def tracker (i : Nat) (s : Value) :=
  Event.call i "tree_store::page_store::page_manager::InMemoryState::get_region_tracker_mut" [s]

def region (i : Nat) (s n : Value) :=
  Event.call i "tree_store::page_store::page_manager::InMemoryState::get_region_mut" [s, n]

def counter (b op : Body) :=
  let test := Event.call 0 enabled.path [.input 1]
  trace b [0] = some [test, .branch (.result 0) 0, .returned unit] ∧
  trace b [1] = some [test, .branch (.result 0) 1,
    locked 2 (member 1 1), unwrap 3 2, derefMut 4 (.result 3),
    .call 5 op.path [.result 4, .input 2], .drop (.result 3), .returned unit]

def Tracking :=
  trace ignored [] = some [
    .call 0 "core::sync::atomic::Atomic::<bool>::new" [.lit 0],
    .call 1 "sync::spin::Mutex::<T>::new"
      [.op "tree_store::page_store::base::PageTrackerPolicy::Ignore" []],
    .returned (.op "tree_store::page_store::base::PageTracker"
      [.result 0, .result 1])] ∧
  trace enabled [] = some [
    .call 0 "core::sync::atomic::Atomic::<bool>::load"
      [member 1 0, .op "core::sync::atomic::Ordering::Relaxed" []],
    .returned (.result 0)] ∧
  counter track addTracked ∧ counter untrack removeTracked ∧
  trace addTracked [1, 1] = some [.branch (.tag (.input 1)) 1,
    .call 3 "alloc::collections::BTreeSet::<T, A>::insert" [member 1 0, .input 2],
    .branch (.result 3) 1, .returned unit] ∧
  trace removeTracked [1, 1] = some [.branch (.tag (.input 1)) 1,
    .call 3 "alloc::collections::BTreeSet::<T, A>::remove" [member 1 0, .input 2],
    .branch (.result 3) 1, .returned unit] ∧
  trace reset [] = some [locked 0 (member 1 1), unwrap 1 0, derefMut 2 (.result 1),
    .call 3 resetPolicy.path [.result 2], .drop (.result 1), .returned (.result 3)] ∧
  trace resetPolicy [1, 0, 1] = some [.branch (.tag (.input 1)) 1,
    .branch (.lit 0) 0, .call 5 "core::default::Default::default" [],
    .call 6 "core::mem::replace" [.input 1,
      .op "tree_store::page_store::base::PageTrackerPolicy::Track" [.result 5]],
    arm 6 1, .returned (payload 6)]

def Addresses := OwnershipCode.Address ∧
  trace number [0, 0, 0] = some [.branch (.lit 0) 0, .branch (.lit 0) 0,
    .branch (.lit 0) 0, .returned (.op "tree_store::page_store::base::PageNumber"
      [.input 1, .input 2, .input 3])]

def into (i : Nat) := Event.call i "core::convert::Into::into" [member 1 9]
def cast (i : Nat) (x : Value) := Event.call i "core::convert::TryInto::try_into" [x]

-- The regional hint uses the merged order. The invalidated address
-- range and cancelled write both use the original page and order.
def Release :=
  trace release [] = some [
    .call 0 releaseHelper.path [.input 1, .input 2, .input 3], .returned unit] ∧
  trace releaseHelper [] = some [
    .call 0 untrack.path [.input 3, .input 2], locked 1 (member 1 2),
    unwrap 2 1, derefMut 3 (.result 2), region 4 (.result 3) (member 2 0),
    .call 5 free.path [.result 4, member 2 1, member 2 2], derefMut 6 (.result 2),
    tracker 7 (.result 6), .call 8 mark.path [.result 7, .result 5, member 2 0],
    into 9, call 10 9 (.input 2), checked (difference 10),
    cast 12 (val (difference 10)), unwrap 13 12, deref 14 (member 1 1),
    .call 15 "tree_store::page_store::cached_file::PagedCachedFile::invalidate_cache"
      [.result 14, field 10 0, .result 13], deref 16 (member 1 1),
    .call 17 "tree_store::page_store::cached_file::PagedCachedFile::cancel_pending_write"
      [.result 16, field 10 0, .result 13], .drop (.result 2), .returned unit] ∧
  trace mark [1, 0] = some [
    .call 0 "core::convert::Into::into" [.input 2],
    .call 1 "core::ops::RangeInclusive::<Idx>::new" [.lit 0, .result 0],
    iterator 2 (.result 1), next 4 (.result 2), arm 4 1,
    .call 7 "core::ops::IndexMut::index_mut" [member 1 0, payload 4],
    .call 9 "tree_store::page_store::bitmap::BtreeBitmap::clear" [.result 7, .input 3],
    next 4 (.result 2), arm 4 0, .returned unit]

def allocateVia (b : Body) (low : Nat) :=
  trace b [0] = some [.call 0 allocateHelper.path [.input 1, .input 2, .lit low],
    arm 0 0, .call 2 "tree_store::page_store::base::Page::get_page_number" [payload 0],
    .call 3 track.path [.input 3, .result 2], .returned (.result 0)]

def order := [
  Event.call 0 "tree_store::page_store::page_manager::TransactionalMemory::get_page_size"
    [.input 1], .call 1 "core::num::<impl usize>::div_ceil" [.input 2, .result 0],
  .call 2 ceil.path [.result 1], locked 3 (member 1 2), unwrap 4 3,
  derefMut 5 (.result 4), .call 6 retry.path [.result 5, .result 2, .input 3],
  tried 7 6, arm 7 0]

def write (p : Value) := [
  into 26, call 27 26 p, checked (difference 27),
  cast 29 (val (difference 27)), unwrap 30 29, deref 31 (member 1 1),
  .call 32 "tree_store::page_store::cached_file::PagedCachedFile::write"
    [.result 31, field 27 0, .result 30, .lit 1], tried 33 32, arm 33 0,
  .branch (.lit 0) 0, .call 44 "core::default::Default::default" [],
  .drop (.result 4), ok (.op "tree_store::page_store::base::PageMut"
    [payload 33, p, .result 44])]

def power := Event.call 0 "core::num::<impl usize>::is_power_of_two" [.input 1]

def Allocate :=
  allocateVia allocate 0 ∧ allocateVia lowest 1 ∧
  trace ceil [1] = some [power, .branch (.result 0) 1,
    .call 2 "core::num::<impl usize>::trailing_zeros" [.input 1],
    cast 3 (.result 2), unwrap 4 3, .returned (.result 4)] ∧
  trace ceil [0] = some [power, .branch (.result 0) 0,
    .call 6 "core::num::<impl usize>::next_power_of_two" [.input 1],
    .call 7 "core::num::<impl usize>::trailing_zeros" [.result 6],
    cast 8 (.result 7), unwrap 9 8, .returned (.result 9)] ∧
  trace allocateHelper [0, 1, 0, 0] =
    some (order ++ [.branch (.tag (payload 7)) 1] ++ write (component 7 0)) ∧
  trace allocateHelper [0, 0, 0, 0, 0, 0] = some (order ++ [
    .branch (.tag (payload 7)) 0, derefMut 50 (.result 4),
    .call 14 "tree_store::page_store::page_manager::TransactionalMemory::grow"
      [.input 1, .result 50, .result 2], tried 15 14, arm 15 0,
    derefMut 53 (.result 4), .call 20 retry.path [.result 53, .result 2, .input 3],
    tried 21 20, arm 21 0, .call 23 "core::option::Option::<T>::unwrap" [payload 21]]
    ++ write (.result 23))

def scan := [tracker 1 (.input 1), .call 2 find.path [.result 1, .input 2]]
def attempt (n i : Nat) (b : Body) :=
  scan ++ [arm 2 1, region 4 (.input 1) (payload 2), .branch (.input 3) n,
    .call i b.path [.result 4, .input 2]]

def hit (i : Nat) := [arm i 1,
  .call 12 number.path [payload 2, payload i, .input 2], ok (just (.result 12))]

def unset (i : Nat) (x : Value) :=
  Event.call i "tree_store::page_store::bitmap::BtreeBitmap::find_first_unset" [x]

-- The region tracker only supplies hints. The per-order bitmap must
-- actually supply an unset bit, and set it, before returning an index.
def Search :=
  trace retry [0] = some (scan ++ [arm 2 0, ok nothing]) ∧
  trace retry [1, 0, 1] = some (attempt 0 9 alloc ++ hit 9) ∧
  trace retry [1, 1, 1] = some (attempt 1 7 findLow ++ hit 7) ∧
  trace retry [1, 0, 0, 0] = some (attempt 0 9 alloc ++ [
    arm 9 0, tracker 14 (.input 1),
    .call 15 "tree_store::page_store::region::RegionTracker::mark_full"
      [.result 14, .input 2, payload 2]] ++ scan ++ [arm 2 0, ok nothing]) ∧
  trace find [] = some [.call 0 "core::ops::Index::index"
    [member 1 0, .op "Cast(IntToInt)" [.input 2]],
    unset 1 (.result 0), .returned (.result 1)] ∧
  trace takeBit [1] = some [unset 0 (.input 1), tried 1 0, arm 1 1,
    errorExit 5 1, .returned (.result 5)] ∧
  trace takeBit [0] = some [unset 0 (.input 1), tried 1 0, arm 1 0,
    .call 4 "tree_store::page_store::bitmap::BtreeBitmap::set" [.input 1, payload 1],
    .returned (just (payload 1))]

def bitmap (i : Nat) (d : Value) :=
  Event.call i "tree_store::page_store::buddy_allocator::BuddyAllocator::get_order_free_mut"
    [.input 1, d]

def clear (i j : Nat) (x : Value) :=
  Event.call i "tree_store::page_store::bitmap::BtreeBitmap::clear" [.result j, x]

def atTop (bit : Nat) := Event.branch (.op "Eq" [.input 3, member 1 2]) bit

def inspect := [atTop 0, bitmap 4 (.input 3), .call 5 buddy.path [.input 2],
  .call 6 "tree_store::page_store::bitmap::BtreeBitmap::len" [.result 4]]

def above (bit : Nat) := Event.branch (.op "Ge" [.result 5, .result 6]) bit
def bitAt := Event.call 9 "tree_store::page_store::bitmap::BtreeBitmap::get"
  [.result 4, .result 5]

def finish := [clear 12 4 (.input 2), .returned (.input 3)]

def Merge :=
  trace free [0] = some [.branch (.lit 0) 0,
    .call 7 give.path [.input 1, .input 2, .input 3], .returned (.result 7)] ∧
  trace buddy [] = some [.returned (.op "BitXor" [.input 1, .lit 1])] ∧
  trace parent [] = some [.check (.op "Eq" [.lit 2, .lit 0]) false,
    .returned (.op "Div" [.input 1, .lit 2])] ∧
  trace give [1] = some [atTop 1, bitmap 1 (.input 3), clear 2 1 (.input 2),
    .returned (.input 3)] ∧
  trace give [0, 1] = some (inspect ++ [above 1] ++ finish) ∧
  trace give [0, 0, 1] = some (inspect ++ [
    above 0, bitAt, .branch (.result 9) 1] ++ finish) ∧
  trace give [0, 0, 0] = some (inspect ++ [above 0, bitAt, .branch (.result 9) 0,
    .call 14 "tree_store::page_store::bitmap::BtreeBitmap::set" [.result 4, .result 5],
    .call 15 parent.path [.input 2], checked (add (.input 3)),
    .call 17 give.path [.input 1, .result 15, val (add (.input 3))],
    .returned (.result 17)])

def twiceIndex (x : Value) := mul x (.lit 2)
def left (x : Value) := val (twiceIndex x)
def children (x : Value) := pair (left x) (val (add (left x)))
def splitChecks (x : Value) :=
  [checked (twiceIndex x), checked (twiceIndex x), checked (add (left x))]

def tooLarge (bit : Nat) :=
  Event.branch (.op "Gt" [.input 2, member 1 2]) bit

def takePage := [tooLarge 0, bitmap 2 (.input 2),
  .call 3 takeBit.path [.result 2]]

def recurse := takePage ++ [arm 3 0, checked (add (.input 2)),
  .call 7 take.path [.input 1, val (add (.input 2))], tried 8 7]

def disabled := Event.branch (.lit 0) 0

def Split :=
  trace alloc [] = some [
    .call 0 take.path [.input 1, .input 2], .returned (.result 0)] ∧
  trace take [1] = some [tooLarge 1, .returned nothing] ∧
  trace take [0, 1] = some (takePage ++ [arm 3 1, .returned (just (payload 3))]) ∧
  trace take [0, 0, 1] =
    some (recurse ++ [arm 8 1, errorExit 12 8, .returned (.result 12)]) ∧
  trace take [0, 0, 0, 0, 0] = some (recurse ++ [arm 8 0] ++
    splitChecks (payload 8) ++ [bitmap 16 (.input 2), disabled, disabled,
      clear 29 16 (.field (children (payload 8)) 1),
      .returned (just (.field (children (payload 8)) 0))])

def candidate := [next 10 (.input 24), arm 10 1,
  .call 12 take.path [.input 1, payload 10]]

def pick := candidate ++ [arm 12 1,
  checked (mul (payload 12) (.input 16))]

def better (bit : Nat) :=
  Event.branch (.op "Lt" [val (mul (payload 12) (.input 16)), .input 3]) bit

def bump := checked (twiceIndex (.input 16))
def belowBest := sub (member 13 1) (.lit 1)
def descend (bit : Nat) := Event.branch (.op "Gt" [member 13 1, .input 2]) bit

-- Carry the best index at the requested order, the corresponding
-- allocation, the multiplier and the iterator. A higher-order miss
-- keeps both parts of the best candidate, just like a worse hit.
def ranking := [1, 2, 3, 13, 16, 24]
def ranked (index allocation : Value) :=
  [.input 1, .input 2, index, allocation, val (twiceIndex (.input 16)), .input 24]

def Lowest :=
  trace findLow [1] = some [.call 0 take.path [.input 1, .input 2],
    tried 1 0, arm 1 1, errorExit 5 1, .returned (.result 5)] ∧
  slice findLow 0 10 [0] = some [.call 0 take.path [.input 1, .input 2],
    tried 1 0, arm 1 0, checked (add (.input 2)),
    .call 7 "core::ops::RangeInclusive::<Idx>::new" [val (add (.input 2)), member 1 2],
    iterator 8 (.result 7), .stopped 10] ∧
  origins findLow 0 10 [0] ranking =
    some [.input 1, .input 2, payload 1, pair (payload 1) (.input 2), .lit 2, .result 8] ∧
  turn findLow 10 [1, 1, 1] = some (pick ++ [better 1,
    .call 17 give.path [.input 1, member 13 0, member 13 1], bump, .stopped 10]) ∧
  turnOrigins findLow 10 [1, 1, 1] ranking =
    some (ranked (val (mul (payload 12) (.input 16))) (pair (payload 12) (payload 10))) ∧
  turn findLow 10 [1, 1, 0] = some (pick ++ [better 0,
    .call 19 give.path [.input 1, payload 12, payload 10], bump, .stopped 10]) ∧
  turnOrigins findLow 10 [1, 1, 0] ranking = some (ranked (.input 3) (.input 13)) ∧
  turn findLow 10 [1, 0] = some (candidate ++ [arm 12 0, bump, .stopped 10]) ∧
  turnOrigins findLow 10 [1, 0] ranking = some (ranked (.input 3) (.input 13)) ∧
  slice findLow 10 25 [0] = some [next 10 (.input 24), arm 10 0, .stopped 25] ∧
  origins findLow 10 25 [0] [1, 2, 3, 13] =
    some [.input 1, .input 2, .input 3, .input 13] ∧
  turn findLow 25 [1, 0, 0] = some ([descend 1] ++ splitChecks (member 13 0)
    ++ [checked belowBest, bitmap 30 (val belowBest), disabled, disabled,
        clear 43 30 (.field (children (member 13 0)) 1), checked belowBest,
        .stopped 25]) ∧
  turnOrigins findLow 25 [1, 0, 0] [1, 2, 3, 13] = some [.input 1, .input 2, .input 3,
    pair (.field (children (member 13 0)) 0) (val belowBest)] ∧
  let indices := pair (member 13 0) (.input 3)
  resume findLow none (.next 25 .input [0, 1] id) = some [descend 0,
    .branch (.op "Eq" [.field indices 0, .field indices 1]) 1,
    .returned (just (member 13 0))]

def Law := Tracking ∧ Addresses ∧ Release ∧ Allocate ∧ Search ∧
  Merge ∧ Split ∧ Lowest

end MVCC.BuddyCode
