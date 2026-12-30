-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PathCode

namespace MVCC.MoveCode
open Flow TxMoveMir EditCode
open PathCode (next into child somePage getPage tree)

def leafBuffer (pc size : Nat) :=
  alloc pc (member 1 5) (.result size) (member 1 6)
def branchBuffer (pc size : Nat) :=
  alloc pc (member 1 4) (.result size) (member 1 5)
def leafInit (pc mem : Nat) (n bytes : Value) :=
  Event.call pc "tree_store::btree_base::RawLeafBuilder::<'a>::new"
    [.result mem, n, member 1 1, member 1 2, bytes]
def branchInit (pc mem : Nat) (n : Value) :=
  Event.call pc "tree_store::btree_base::RawBranchBuilder::<'b>::new"
    [.result mem, n, member 1 3]
def minus (a b : Value) := Value.field (.op "SubWithOverflow" [a, b]) 0

-- A builder writes the payload of a successful allocate. Splitting
-- consumes two such grants. A failed second call gives no second page.
def Builders :=
  sectionEvents leaf 0 12 [0] [3, 22, 11] = some [leafBuffer 3 2,
    mutBytes 22 (payload 4), leafInit 11 22 (.result 10) (member 1 3), .stopped 12] ∧
  sectionEvents branch 0 16 [1, 0] [7, 35, 15] = some [branchBuffer 7 6,
    mutBytes 35 (payload 8), branchInit 15 35 (.result 14), .stopped 16] ∧
  sectionEvents TxMoveMir.splitLeaf 42 50 [0] [43, 91, 49] = some [leafBuffer 43 42,
    mutBytes 91 (payload 44), leafInit 49 91 (.input 6) (.input 7), .stopped 50] ∧
  sectionEvents TxMoveMir.splitLeaf 65 76 [0] [66, 92, 75] = some [leafBuffer 66 65,
    mutBytes 92 (payload 67), leafInit 75 92 (minus (.result 72) (.input 6))
      (minus (member 1 3) (.input 7)), .stopped 76] ∧
  sectionEvents TxMoveMir.splitBranch 21 30 [0] [22, 86, 29] = some [branchBuffer 22 21,
    mutBytes 86 (payload 23), branchInit 29 86 (.input 31), .stopped 30] ∧
  sectionEvents TxMoveMir.splitBranch 49 60 [0] [50, 87, 59] = some [branchBuffer 50 49,
    mutBytes 87 (payload 51), branchInit 59 87 (minus (minus (.result 56)
      (.input 31)) (.lit 1)), .stopped 60] ∧
  sectionEvents buildExcept 0 12 [0] [3, 5] = some [
    .call 3 "tree_store::btree_base::LeafBuilder::<'a, 'b>::new"
      [allocator, .result 0, .input 3, .result 1, .result 2],
    .call 5 leaf.path [.result 3], .stopped 12] ∧
  TxMoveMir.splitLeaf.path = EditCode.splitLeaf ∧
  TxMoveMir.splitBranch.path = EditCode.splitBranch ∧ buildExcept.path = EditCode.except

def map := Value.input 47
def pages := Value.input 43
def path := Value.input 62

def pageAt (i : Nat) :=
  Event.call i "tree_store::btree::PagePath::page_number" [path]
def memberOf (i : Nat) (v : Value) :=
  Event.call i "alloc::collections::BTreeMap::<K, V, A>::contains_key" [map, v]
def add (i : Nat) (a b : Value) :=
  Event.call i "alloc::collections::BTreeMap::<K, V, A>::insert" [map, a, b]
def ignore (i : Nat) :=
  Event.call i "tree_store::page_store::base::PageTracker::ignore" []
def low (i j k : Nat) :=
  Event.call i AllocationMir.lowest.path [pages, .result j, .result k]
def checked (v : Value) :=
  Event.check (.op "Lt" [.lit 0, .op "PtrMetadata" [v]]) true
def first (i : Nat) := Value.index (.result i) (.lit 0)

-- The first write is a one-byte tag copy, even when the candidate
-- turns out to be too high and is immediately returned. There is no
-- live PageMut when its number is recorded in the relocation map.
def tag (i j : Nat) (a b : Value) :=
  [memory i a, checked (.result i), mutBytes j b,
   checked (.op "RawPtr(FakeForPtrMetadata)" [.result j]),
   .store (first j) (first i)]

def tryMove (b : Nat) :=
  [pageAt 31, memberOf 32 (.result 31), .branch (.result 32) 0,
   pageAt 35, getPage 36 pages (.result 35), tried 37 36, arm 37 0,
   memory 141 (payload 37), length 42 (.result 141), ignore 43, low 44 42 43,
   tried 45 44, arm 45 0, .drop (.result 43), number 50 (payload 45)] ++
  tag 51 53 (payload 37) (payload 45) ++
  [drop 55 (payload 45), pageAt 56,
   .call 57 "core::cmp::PartialOrd::lt" [.result 50, .result 56],
   .branch (.result 57) b]

def parentStep (b : Nat) :=
  [next 64 (.input 132), arm 64 1, memberOf 66 (payload 64), .branch (.result 66) b]

def Plan :=
  sectionEvents compact 0 25 [0, 0] [139, 19, 20] = some [
    .call 139 "tree_store::table_tree::TableTreeMut::page_allocator" [field 3 3],
    cloned 19 (.result 139), .call 20 "core::default::Default::default" [],
    .stopped 25] ∧
  origins compact 0 25 [0, 0] [43, 47] = some [.result 19, .result 20] ∧
  slice compact 31 34 [1] = some [
    pageAt 31, memberOf 32 (.result 31), .branch (.result 32) 1, .stopped 34] ∧
  slice compact 31 95 [0, 0, 0, 0] = some (tryMove 0 ++ [ignore 93,
    .call 94 AllocationMir.free.path [pages, .result 50, .result 93], .stopped 95]) ∧
  slice compact 31 64 [0, 0, 0, 1] = some (tryMove 1 ++ [
    pageAt 59, add 60 (.result 59) (.result 50),
    .call 61 "tree_store::btree::PagePath::parents" [path],
    into 62 (.result 61), .stopped 64]) ∧
  turn compact 64 [1, 1] = some (parentStep 1 ++ [.stopped 64]) ∧
  turn compact 64 [1, 0, 0, 0] = some (parentStep 0 ++ [
    getPage 70 pages (payload 64), tried 71 70, arm 71 0, memory 143 (payload 71),
    length 76 (.result 143), ignore 77, low 78 76 77, tried 79 78, arm 79 0,
    .drop (.result 77), number 84 (payload 79)] ++ tag 85 87 (payload 71) (payload 79) ++
    [drop 89 (payload 79), add 90 (payload 64) (.result 84),
     .drop (payload 71), .stopped 64])

def tables (b : Nat) :=
  [Event.call 103 "alloc::collections::BTreeMap::<K, V, A>::is_empty" [map],
   .branch (.result 103) b, .call 107 moveTables.path [.input 10, map],
   tried 108 107, arm 108 0, .call 147 moveTables.path [.input 28, map], .stopped 113]

def Forward :=
  slice compact 103 113 [0, 0] = some (tables 0) ∧
  slice compact 103 113 [1, 0] = some (tables 1) ∧
  sectionEvents moveTables 8 25 [1, 0, 0] [22, 23, 24] = some [
    cloned 22 (member 1 2), cloned 23 (member 1 4),
    .call 24 moveContents.path
      [.result 49, .result 22, .result 23, .input 2], .stopped 25] ∧
  sectionEvents moveTables 8 39 [0] [54] = some [
    .call 54 relocate.path [tree, .input 2], .stopped 39] ∧
  sectionEvents relocate 0 7 [] [6] = some [
    .call 6 relocateUntyped.path [.result 5, .input 2], .stopped 7] ∧
  sectionEvents relocateUntyped 0 3 [1] [2] = some [
    .call 2 movePage.path [.input 1, component 0 0, .input 2], .stopped 3]

def lookup (b : Nat) :=
  [getPage 0 tree inputPage, tried 1 0, arm 1 0,
   .call 61 "alloc::collections::BTreeMap::<K, V, A>::get" [.input 3, inputPage],
   arm 61 b]

def copyPage (kind : Nat) :=
  lookup 1 ++ [writable 8 tree (payload 61), tried 9 8, arm 9 0,
    mutBytes 62 (payload 9), memory 15 (payload 1),
    copy 16 (.result 62) (.result 15), memory 17 (payload 1),
    checked (.result 17), .branch (first 17) kind]

def visit (b : Nat) :=
  [next 28 (.input 58), arm 28 1, child 30 (.input 46) (payload 28),
   somePage 32 30, .call 33 movePage.path [.input 1, .result 32, .input 3],
   tried 34 33, arm 34 0, .branch (.tag (payload 34)) b]

def finish (b : Nat) :=
  [deref 42 (member 1 2), locked 43 (.result 42), unwrap 44 43, ignore 45,
   .call 46 AllocationMir.freeOwned.path [tree, inputPage, .result 45],
   .branch (.result 46) b]

-- A miss stops this subtree, even if the map contains requests below
-- it. Read the old page and direct every write to the mapped page.
def Relocate :=
  trace movePage [0, 0] = some (lookup 0 ++ [.drop (payload 1), ok nothing]) ∧
  slice movePage 0 42 [0, 1, 0, 1] = some (copyPage 1 ++ [.stopped 42]) ∧
  slice movePage 0 28 [0, 1, 0, 2] = some (copyPage 2 ++ [
    .call 21 "tree_store::btree_base::BranchAccessor::<'b, T>::new"
      [payload 1, member 1 3], mutBytes 23 (payload 9),
    openBranch 24 (.result 23),
    .call 25 "tree_store::btree_base::BranchAccessor::<'b, T>::count_children"
      [.result 21],
    into 26 (.op "core::ops::Range" [.lit 0, .result 25]), .stopped 28]) ∧
  origins movePage 0 28 [0, 1, 0, 2] [15, 46, 50, 58] =
    some [payload 9, .result 21, .result 24, .result 26] ∧
  turn movePage 28 [1, 0, 0] = some (visit 0 ++ [.stopped 28]) ∧
  turn movePage 28 [1, 0, 1] = some (visit 1 ++ [
    redirect 39 (.input 50) (payload 28)
      (.field (component 34 0) 0) (.field (component 34 0) 1), .stopped 28]) ∧
  slice movePage 42 53 [0] = some (finish 0 ++ [
    derefMut 49 (.result 44), push 50 (.result 49) inputPage,
    number 52 (.input 15), .stopped 53]) ∧
  slice movePage 42 53 [1] = some (finish 1 ++ [
    number 52 (.input 15), .stopped 53]) ∧
  exitEvents movePage 52 [] [52] = some [
    number 52 (.input 15), ok (just (pair (.result 52) deferred))] ∧
  events retire [] [0] = some [
    .call 0 AllocationMir.conditional.path [tree, inputPage, member 1 1, member 1 2],
    .store (member 1 5) (.result 1), .returned unit]

def Inventory :=
  sites compact AllocationMir.lowest.path = [44, 78] ∧ sites compact mutName = [53, 87] ∧
  sites compact "alloc::collections::BTreeMap::<K, V, A>::insert" = [60, 90] ∧
  sites movePage AllocationMir.mutable.path = [8] ∧ sites movePage mutName = [23, 62] ∧
  sites leaf mutName = [22] ∧ sites branch mutName = [35] ∧
  sites TxMoveMir.splitLeaf mutName = [91, 92] ∧ sites TxMoveMir.splitBranch mutName = [86, 87]

def Law := Builders ∧ Plan ∧ Forward ∧ Relocate ∧ Inventory

end MVCC.MoveCode
