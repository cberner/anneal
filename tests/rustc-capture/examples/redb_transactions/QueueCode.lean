-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableCode
import PublishMir
import CommitCode

namespace MVCC.QueueCode
open Flow ReclaimCode TableMir CommitMir

def clearList (i j : Nat) :=
  Event.call i "tree_store::table_tree::PageListMut::clear" [.result j]

def drain (i : Nat) (x r : Value) :=
  Event.call i "alloc::vec::Vec::<T, A>::drain" [x, r]

def chunk (bound len n take into : Nat) (v : Value) :=
  let start := Value.op "SubWithOverflow" [.result len, .result n]
  [Event.call n "core::cmp::min" [.result len, .lit bound],
   .check (.field start 1) false, drain take v (fromKey (.field start 0)),
   iterator into (.result take)]

def stepPage (i : Nat) := Event.check (.field (add (.input i)) 1) false

-- Allocation and retirement tables carry the original epoch through a
-- flush, even when writing an earlier non-durable transaction's record.
-- Split at each outer loop head so the reservation has to use the
-- current pagination id, including on the second and later chunks.
def carried (b : Body) (head : Nat) (ds locals : List Nat) :=
  turnOrigins b head ds locals = some (locals.map Value.input)

def Data :=
  trace storeData [0] = some [isEmpty 0 (.input 2),
    .call 1 storeFor.path [.input 1, member 1 4, .input 2], tried 2 1, arm 2 0,
    ok (.op "Not" [.result 0])] ∧
  slice storeFor 0 10 [0] = some [locked 0 (member 1 6), unwrap 1 0,
    derefMut 2 (.result 1), table 3 (.result 2) data, tried 4 3, arm 4 0, .stopped 10] ∧
  origins storeFor 0 10 [0] [2, 3, 7, 18] =
    some [.input 2, .input 3, payload 4, .lit 0] ∧
  slice storeFor 10 28 [0, 0] = some ([isEmpty 10 (.input 3), .branch (.result 10) 0,
    listSize 13 (.lit 400), raw 14 (.input 2),
    reserve 15 (.input 7) (key (.result 14) (.input 18)) 13,
    tried 16 15, arm 16 0, length 52 (.input 3), asMut 21 (payload 16),
    clearList 22 21] ++ chunk 400 52 23 25 26 (.input 3) ++ [.stopped 28]) ∧
  origins storeFor 10 28 [0, 0] [2, 3, 7, 18, 30, 58] =
    some [.input 2, .input 3, .input 7, .input 18, payload 16, .result 26] ∧
  turn storeFor 28 [1, 0] = some [next 28 (.input 58), arm 28 1,
    .branch (.lit 0) 0, asMut 40 (.input 30), back 41 40 28, .stopped 28] ∧
  carried storeFor 28 [1, 0] [2, 3, 7, 18, 30, 58] ∧
  slice storeFor 28 10 [0] = some [next 28 (.input 58), arm 28 0,
    .drop (.input 58), stepPage 18, .drop (.input 30), .stopped 10] ∧
  origins storeFor 28 10 [0] [2, 3, 7, 18] =
    some [.input 2, .input 3, .input 7, .field (add (.input 18)) 0]

def Allocations :=
  slice writeAllocation 0 1 [] = some [.stopped 1] ∧
  origins writeAllocation 0 1 [] [1, 2, 3, 4] =
    some [.input 1, .input 2, .input 3, .lit 0] ∧
  slice writeAllocation 1 20 [0, 0] = some ([isEmpty 1 (.input 3),
    .branch (.result 1) 0, listSize 4 (.lit 400), raw 5 (.input 2),
    reserve 6 (.input 1) (key (.result 5) (.input 4)) 4,
    tried 7 6, arm 7 0, length 30 (.input 3), asMut 13 (payload 7),
    clearList 14 13] ++ chunk 400 30 15 17 18 (.input 3) ++ [.stopped 20]) ∧
  origins writeAllocation 1 20 [0, 0] [1, 2, 3, 4, 16, 44] =
    some [.input 1, .input 2, .input 3, .input 4, payload 7, .result 18] ∧
  turn writeAllocation 20 [1] = some [next 20 (.input 44), arm 20 1,
    asMut 22 (.input 16), back 24 22 20, .stopped 20] ∧
  carried writeAllocation 20 [1] [1, 2, 3, 4, 16, 44] ∧
  slice writeAllocation 20 1 [0] = some [next 20 (.input 44), arm 20 0,
    .drop (.input 44), stepPage 4, .drop (.input 16), .stopped 1] ∧
  origins writeAllocation 20 1 [0] [1, 2, 3, 4] =
    some [.input 1, .input 2, .input 3, .field (add (.input 4)) 0]

-- The promoted name denotes SYSTEM_FREED_TABLE. The callback captures
-- local 37 by mutable reference and sets it only on a stored page.
-- Resume after the call with that store, including the case where the
-- whole chunk was diverted to the deferred writer's private vector.
def capturing :=
  fetch storeSystem 13 = some ⟨[
    .bind 42 (.use (.read ⟨43, []⟩)), .bind 47 (.use (.read ⟨3, []⟩)),
    .bind 48 (.use (.read ⟨4, []⟩)), .bind 49 (.mutRef ⟨5, []⟩),
    .bind 50 (.use (.read ⟨1, []⟩)), .bind 51 (.mutRef ⟨37, []⟩),
    .bind 46 (.op systemPage.path [.read ⟨47, []⟩, .read ⟨48, []⟩,
      .read ⟨49, []⟩, .read ⟨50, []⟩, .read ⟨51, []⟩])],
    .call "tree_store::table_tree::TableTreeMut::open_table_and_flush_table_root"
      [.read ⟨41, []⟩, .read ⟨42, []⟩, .read ⟨46, []⟩] 40 (some 14)⟩

def stored (pages : List Nat) : Option Value :=
  match pages with
  | [] => some (.lit 0)
  | _ :: _ =>
    match (turn systemPage 35 [1, 0]).map (List.filter (focus [])) with
    | some [.store (.field (.input 1) 4) flag, .stopped 35] => some flag
    | _ => none

def record (pages : List Nat) : Option (List Event) :=
  match run storeSystem (some 14) (.next 0 .input [1, 0] id) with
  | .done before env =>
    match env 37 with
    | .lit 0 =>
      (stored pages).bind fun flag =>
        (resume storeSystem none (.next 14 (put env 37 flag) [0] id)).map fun after =>
          (before.dropLast ++ after).filter (focus [12, 13, 14])
    | _ => none
  | _ => none

def opened := [Event.call 12 "db::TableHandle::name"
  [.name "transactions::WriteTransaction::store_system_freed_pages::promoted[0]"],
  .call 13 "tree_store::table_tree::TableTreeMut::open_table_and_flush_table_root"
    [.input 2, .result 12, .op systemPage.path
      [.input 3, .input 4, .input 5, .input 1, .lit 0]], tried 14 13]

def SystemRecords :=
  capturing ∧
  events storeSystem [1, 1] [2, 4, 5, 6, 7, 13] = some [
    deref 2 (.input 4), locked 4 (.result 2), unwrap 5 4, deref 6 (.result 5),
    isEmpty 7 (.result 6), ok (.lit 0)] ∧
  (∀ pages, record pages = some
    (opened ++ [ok (.lit (Slots.bit (!pages.isEmpty)))])) ∧
  trace nextPage [0, 0] = some [raw 0 (.input 2), inc 1 (.input 2),
    raw 2 (.result 1), .call 3 "tree_store::btree::BtreeMut::<K, V>::range"
      [.input 1, keys 0 2], tried 4 3, arm 4 0,
    .call 20 "core::iter::DoubleEndedIterator::next_back" [payload 4],
    .call 10 "core::option::Option::<core::result::Result<T, E>>::transpose"
      [.result 20], tried 11 10, arm 11 0, mapOr 13 (payload 11) (.lit 0) bumpPage,
    .drop (payload 4), ok (.result 13)] ∧
  trace bumpPage [] = some [
    .call 0 "tree_store::btree_iters::EntryGuard::<K, V>::key" [.input 2],
    .check (.field (add (field 0 1)) 1) false, .drop (.input 2),
    .returned (.field (add (field 0 1)) 0)] ∧
  slice systemPage 0 7 [0] = some [
    .call 0 nextPage.path [.input 2, member 1 0], tried 1 0, arm 1 0,
    .stopped 7] ∧
  origins systemPage 0 7 [0] [1, 2, 3] = some [.input 1, .input 2, payload 1] ∧
  slice systemPage 7 35 [0, 0] = some ([
    deref 7 (member 1 1), locked 8 (.result 7), unwrap 9 8, deref 10 (.result 9),
    isEmpty 11 (.result 10), .branch (.result 11) 0, .drop (.result 9),
    listSize 15 (.lit 200), raw 16 (member 1 0),
    .call 17 "tree_store::btree::BtreeMut::<K, V>::insert_reserve"
      [.input 2, key (.result 16) (.input 3), .result 15], tried 18 17, arm 18 0,
    deref 57 (member 1 1), locked 23 (.result 57), unwrap 24 23,
    deref 25 (.result 24), length 26 (.result 25), asMut 27 (payload 18),
    clearList 28 27, derefMut 29 (.result 24)] ++ chunk 200 26 30 32 33 (.result 29)
    ++ [.stopped 35]) ∧
  origins systemPage 7 35 [0, 0] [1, 2, 3, 31, 43, 69] =
    some [.input 1, .input 2, .input 3, payload 18, .result 24, .result 33] ∧
  carried systemPage 35 [1, 0] [1, 2, 3, 31, 43, 69] ∧
  carried systemPage 35 [1, 1, 0] [1, 2, 3, 31, 43, 69] ∧
  carried systemPage 35 [1, 1, 1] [1, 2, 3, 31, 43, 69] ∧
  slice systemPage 35 7 [0] = some [next 35 (.input 69), arm 35 0,
    .drop (.input 69), .call 49 "core::mem::drop" [.input 31],
    stepPage 3, .drop (.input 43), .stopped 7] ∧
  origins systemPage 35 7 [0] [1, 2, 3] =
    some [.input 1, .input 2, .field (add (.input 3)) 0]

def store := [asMut 45 (.input 31), back 46 45 35,
  .store (member 1 4) (.lit 1), .stopped 35]

def check := [next 35 (.input 69), arm 35 1, .branch (.tag (member 1 2)) 1,
  deref 39 (.field (member 1 3) 1),
  .call 40 UnpersistedMir.member.path [.result 39, payload 35]]

def all := Value.op "core::ops::RangeFull" []

-- A deferred writer diverts unpersisted system pages twice, including
-- ones retired while updating the freed table itself. Only the durable
-- path can drain its residual system list unconditionally.
def Divert :=
  turn systemPage 35 [1, 0] = some ([next 35 (.input 69), arm 35 1,
    .branch (.tag (member 1 2)) 0] ++ store) ∧
  turn systemPage 35 [1, 1, 0] =
    some (check ++ [.branch (.result 40) 0] ++ store) ∧
  turn systemPage 35 [1, 1, 1] = some (check ++ [.branch (.result 40) 1,
    push 42 (.field (member 1 2) 0) (payload 35), .stopped 35]) ∧
  trace postFilter [] = some [deref 0 (member 1 0),
    .call 1 UnpersistedMir.member.path [.result 0, .input 2], .returned (.result 1)] ∧
  sectionEvents volatileCommit 0 37 [0, 0, 1, 0, 0]
    [101, 13, 102, 21, 22, 23, 24, 25, 27, 29, 34] =
    some [vec 101,
      .call 13 "transactions::SystemNamespace::system_freed_pages" [.result 12],
      deref 102 (.result 13), locked 21 (.result 102), unwrap 22 21,
      derefMut 23 (.result 22), .call 24 "alloc::vec::Vec::<T, A>::extract_if"
        [.result 23, all, .op postFilter.path [member 1 1]],
      iterator 25 (.result 24), next 27 (.result 25),
      push 29 (.result 101) (payload 27), next 27 (.result 25),
      .call 34 storeSystem.path
        [.input 1, field 33 0, member 1 4, .result 13, just (.result 101)],
      .stopped 37] ∧
  ∀ bounded p ps, (CommitCode.afterSweep bounded (p :: ps) (some 35) [0, 0]).map
    (List.filter (focus [0, 13, 74])) = some [
    inc 0 (member 1 4),
    .call 13 "transactions::SystemNamespace::system_freed_pages" [.result 12],
    .call 74 storeSystem.path
      [.input 1, payload 25, .result 0, .result 13, nothing], .stopped 35]

def Release :=
  origins volatileCommit 0 80 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [22, 168] =
    some [.result 101, .result 108] ∧
  slice volatileCommit 75 80 [0] = some [.branch (.tag (.input 138)) 0,
    iterator 108 (.input 22), .stopped 80] ∧
  turn volatileCommit 80 [1, 1] = some [next 80 (.input 168), arm 80 1,
    deref 82 (member 1 1), trackNone 84, tryFree 85 (.result 82) (payload 80) 84,
    .drop (.result 84), .branch (.result 85) 1, .stopped 80] ∧
  origins durableCommit 0 93 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [89, 147, 188] =
    some [.result 44, .result 142, .result 91] ∧
  slice durableCommit 85 93 [] = some [
    .call 85 PublishMir.clear.path [.input 169, .input 173], deref 86 (.input 89),
    locked 87 (.result 86), unwrap 88 87, derefMut 89 (.result 88),
    drain 90 (.result 89) all, iterator 91 (.result 90), .stopped 93] ∧
  turn durableCommit 93 [1] = some [next 93 (.input 188), arm 93 1, trackNone 95,
    free 97 (.input 147) (payload 93) 95, .drop (.result 95), .stopped 93]

def Law := Data ∧ Allocations ∧ SystemRecords ∧ Divert ∧ Release

end MVCC.QueueCode
