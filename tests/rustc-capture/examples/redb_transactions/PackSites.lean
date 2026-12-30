-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PackCode

namespace MVCC.PackSites
open Flow PackMir EditCode
open PathCode (into next somePage)
open PackCode (cycle succ)

-- Flush the packer's deferred list even on error. Allocate via the
-- writer's shared PageAllocator. The separate tracker for savepoints
-- is disabled during compaction.
def dispatch (kind : Nat) :=
  [Event.call 0 "tree_store::table_tree_base::InternalTableDefinition::private_get_root"
    [.input 1], arm 0 1,
   .call 2 "tree_store::table_tree_base::InternalTableDefinition::private_get_fixed_key_size"
     [.input 1], .branch (.tag (.input 1)) kind]

def nested (b : Nat) := dispatch 1 ++ [
  .call 6 packChildren.path [component 0 0, .lit 0, .result 2, member 1 3,
    .input 2, .input 3, .input 4], tried 8 6, arm 8 0, .branch (.tag (payload 8)) b]

def outer (root : Value) := [
  Event.call 15 "tree_store::multimap_btree::DynamicCollection::<V>::fixed_width_with"
    [member 1 3],
  .call 17 packTree.path [.input 2, .input 3, root, .result 2, .result 15, .input 4],
  .stopped 18]

def packAll := [
  Event.call 0 packer.path [.input 1, .input 4, .input 5, .input 6],
  .call 1 pack.path [.result 0, member 3 0, .lit 0],
  locked 2 (.input 2), unwrap 3 2, derefMut 4 (.result 3),
  .call 5 "alloc::vec::Vec::<T, A>::append" [.result 4, field 0 2],
  .drop (.result 3), tried 7 1]

def Dispatch :=
  trace compactTables [1] = some [locked 0 (member 1 5), unwrap 1 0,
    deref 2 (.result 1),
    .call 3 "alloc::collections::BTreeMap::<K, V, A>::is_empty" [field 2 0],
    .branch (.result 3) 1, derefMut 5 (.result 1),
    .call 7 packTables.path [field 5 3, .name "transactions::MAX_PAGES_PER_PACK"],
    .drop (.result 1), .returned (.result 7)] ∧
  (∀ bit : Bool, sectionEvents packTables 8 26 [1, 0, 0, Slots.bit bit] [24, 25] =
    some [deref 24 (member 1 4),
      .call 25 packData.path [.result 45, member 1 2, .result 24, .input 2],
      .stopped 26]) ∧
  slice packData 0 18 [1, 0] = some (dispatch 0 ++ [
    .call 17 packTree.path [.input 2, .input 3, payload 0, .result 2,
      member 1 3, .input 4], .stopped 18]) ∧
  slice packData 0 18 [1, 1, 0, 0] = some (nested 0 ++ outer (payload 0)) ∧
  slice packData 0 18 [1, 1, 0, 1] = some (nested 1 ++ [
    .call 13 "tree_store::btree_base::BtreeHeader::new"
      [component 8 0, deferred, component 0 2]] ++ outer (.result 13)) ∧
  trace packer [] = some [MoveCode.ignore 0, .call 1 "alloc::vec::Vec::<T>::new" [],
    .returned (.op "tree_store::btree_pack::Packer"
      [.input 1, .result 0, .result 1, .input 2, .input 3, .input 4])] ∧
  trace packTree [0] = some (packAll ++ [arm 7 0,
    .call 10 "core::option::Option::<T>::map"
      [payload 7, .op "tree_store::btree_pack::pack_tree::{closure#0}" [member 3 2]],
    .drop (.result 0), ok (.result 10)]) ∧
  trace packTree [1] = some (packAll ++ [arm 7 1, errorExit 11 7, .drop (.result 0),
    .returned (.result 11)])

def recurse (b : Nat) :=
  [next 45 (.input 98), arm 45 1, .branch (.op "Eq" [member 1 5, .lit 0]) 0,
   .check (.field (succ (.input 3)) 1) false,
   .call 51 pack.path [.input 1, component 45 0, .field (succ (.input 3)) 0],
   tried 52 51, arm 52 0, .branch (.tag (payload 52)) b]

def singleton (b : Nat) :=
  [Event.call 71 "alloc::vec::Vec::<T, A>::as_slice" [.input 46],
   .branch (.op "Eq" [.op "PtrMetadata" [.result 71], .lit 1]) b]

def release (ret : Value) := [drop 81 (.input 14),
  .call 82 TxMoveMir.retire.path [.input 1, .input 2], .drop (.input 46), ok (just ret)]

def Rebuild :=
  slice pack 97 36 [] = some [deref 96 (.input 46), memory 33 (.input 14),
    length 34 (.result 33),
    .call 35 packLeaves.path [.input 1, .result 96, .result 34, .input 12],
    .stopped 36] ∧
  cycle pack 45 [1, 0, 0, 0] [1, 2, 3, 12, 14, 46, 98] (recurse 0) ∧
  cycle pack 45 [1, 0, 0, 1] [1, 2, 3, 12, 14, 46, 98] (recurse 1 ++ [
    .store (component 45 0) (.field (component 52 0) 0),
    .store (component 45 1) (.field (component 52 0) 1)]) ∧
  slice pack 59 61 [] = some [deref 59 (.input 46),
    .call 60 packBranches.path [.input 1, .result 59, .input 12], .stopped 61] ∧
  resume pack none (.next 71 .input [1] id) = some (singleton 1 ++
    release (pair (.field (MoveCode.first 71) 0) (.field (MoveCode.first 71) 1))) ∧
  resume pack none (.next 71 .input [0, 0] id) = some (singleton 0 ++ [
    deref 74 (.input 46), .call 75 makeBranch.path [.input 1, .result 74],
    tried 76 75, arm 76 0] ++ release (pair (payload 76) deferred)) ∧
  slice packLeaves 69 71 [] = some [
    .call 69 "core::ops::Index::index" [.input 39, member 143 0],
    .call 70 makeLeaf.path [.input 1, .result 69], .stopped 71] ∧
  cycle packLeaves 84 [1, 1] [1, 192] [next 84 (.input 192), arm 84 1,
    .branch (component 84 1) 1,
    .call 88 TxMoveMir.retire.path [.input 1, .field (component 84 0) 0]] ∧
  cycle packBranches 128 [1] [1, 270] [next 128 (.input 270), arm 128 1,
    .call 130 TxMoveMir.retire.path [.input 1, component 128 0]]

def branch (i : Nat) (n : Value) :=
  Event.call i "tree_store::btree_base::BranchBuilder::<'a, 'b>::new"
    [member 1 0, member 1 1, n, member 1 3]

def Builders :=
  slice makeLeaf 0 4 [] = some [length 0 (.input 2),
    .call 1 "tree_store::btree_base::LeafBuilder::<'a, 'b>::new"
      [member 1 0, member 1 1, .result 0, member 1 3, member 1 4],
    into 2 (.input 2), .stopped 4] ∧
  origins makeLeaf 0 4 [] [3, 14] = some [.result 1, .result 2] ∧
  cycle makeLeaf 4 [1] [3, 14] [next 4 (.input 14), arm 4 1,
    .call 7 "tree_store::btree_base::LeafBuilder::<'a, 'b>::push"
      [.input 3, component 4 1, component 4 2]] ∧
  resume makeLeaf none (.next 4 .input [0, 0] id) = some [
    next 4 (.input 14), arm 4 0, .call 8 TxMoveMir.leaf.path [.input 3],
    tried 10 8, arm 10 0, number 12 (payload 10), .drop (payload 10), ok (.result 12)] ∧
  slice makeBranch 0 4 [] = some [length 0 (.input 2), branch 1 (.result 0),
    into 2 (.input 2), .stopped 4] ∧
  origins makeBranch 0 4 [] [2, 3, 13] = some [.input 2, .result 1, .result 2] ∧
  cycle makeBranch 4 [1] [2, 3, 13] [next 4 (.input 13), arm 4 1,
    .call 7 "tree_store::btree_base::BranchBuilder::<'a, 'b>::push_child"
      [.input 3, component 4 0, component 4 1]] ∧
  origins makeBranch 4 14 [0] [3, 36] = some [.input 3, .result 12] ∧
  cycle makeBranch 14 [1] [3, 36] [next 14 (.input 36), arm 14 1,
    .call 16 "core::option::Option::<T>::as_deref" [component 14 2], somePage 18 16,
    .call 19 "tree_store::btree_base::BranchBuilder::<'a, 'b>::push_key"
      [.input 3, .result 18]] ∧
  resume makeBranch none (.next 14 .input [0, 0] id) = some [
    next 14 (.input 36), arm 14 0, .call 17 TxMoveMir.branch.path [.input 3],
    tried 21 17, arm 21 0, number 23 (payload 21), .drop (payload 21), ok (.result 23)] ∧
  slice packBranches 89 93 [] = some [branch 89 (.input 180),
    cloned 90 (.input 167), into 91 (.result 90), .stopped 93] ∧
  origins packBranches 89 93 [] [188, 198] = some [.result 89, .result 91] ∧
  turnOrigins packBranches 93 [1, 0] [188, 198] = some [.input 188, .input 198] ∧
  turnOrigins packBranches 93 [1, 1] [188, 198] = some [.input 188, .input 198] ∧
  slice packBranches 93 112 [0, 0] = some [next 93 (.input 198), arm 93 0,
    .call 96 TxMoveMir.branch.path [.input 188], tried 107 96, arm 107 0,
    number 109 (payload 107), .stopped 112]

def releaseValue (b : Nat) := [next 12 (.input 18), arm 12 1,
  .call 15 "core::option::Option::<T>::as_ref" [member 1 6], somePage 17 15,
  deref 18 (member 1 3),
  .call 19 AllocationMir.freeOwned.path [.result 17, payload 12, .result 18],
  .branch (.result 19) b]

-- Collapsing a subtree frees the same page that was read. A removed
-- set retains the pages until its iterator is dropped, then applies
-- the same free-or-queue test to each page separately.
def Retire :=
  origins removeValue 0 213 [0, 0, 1, 0, 0] [1, 162] =
    some [.input 1, .result 92] ∧
  sectionEvents removeValue 213 142 [1, 0, 1, 1, 0]
    [213, 105, 106, 123, 129, 216, 136, 137, 138, 139, 140, 141] = some [
      .call 213 "tree_store::btree::BtreeMut::<K, V>::get_root" [.input 162],
      PathCode.getPage 105 (member 1 6) (component 213 0), tried 106 105,
      memory 123 (payload 106),
      .call 129 PathMir.treeInsert.path [member 1 5, .result 126, .result 128],
      drop 216 (payload 106), deref 136 (member 1 3), locked 137 (.result 136),
      unwrap 138 137, deref 139 (member 1 4), derefMut 140 (.result 138),
      .call 141 AllocationMir.conditional.path [member 1 6, component 213 0,
        .result 139, .result 140], .stopped 142] ∧
  slice dropSet 0 12 [0] = some [
    .call 0 "core::mem::take" [member 1 0], drop 1 (.result 0),
    .call 2 "alloc::vec::Vec::<T, A>::is_empty" [member 1 4], .branch (.result 2) 0,
    .call 5 "core::option::Option::<T>::as_ref" [member 1 2], somePage 6 5,
    deref 7 (.result 6), locked 8 (.result 7), unwrap 9 8,
    into 10 (member 1 4), .stopped 12] ∧
  origins dropSet 0 12 [0] [1, 8, 18] = some [.input 1, .result 9, .result 10] ∧
  cycle dropSet 12 [1, 1] [1, 8, 18] (releaseValue 1) ∧
  cycle dropSet 12 [1, 0] [1, 8, 18] (releaseValue 0 ++ [
    derefMut 22 (.input 8), push 23 (.result 22) (payload 12)])

def inspect (b : Nat) := [next 5 (.input 11), arm 5 1,
  .call 8 "tree_store::btree_base::LeafAccessor::<'a>::entry" [.input 4, payload 5],
  somePage 10 8,
  .call 11 "tree_store::btree_base::EntryAccessor::<'a>::value" [.result 10],
  .call 12 "types::Value::from_bytes" [.result 11],
  .call 13 "tree_store::multimap_btree::DynamicCollection::<V>::collection_type"
    [.result 12], arm 13 b, .branch (.lit b) b]

def dirty (b : Nat) := inspect 1 ++ [
  .call 18 "tree_store::multimap_btree::DynamicCollection::<V>::as_subtree" [.result 12],
  owner 19 (member 1 0) (field 18 0), .branch (.result 19) b]

-- The callback receives the private leaf from dirty_leaf_visitor.
-- A second independent membership test gates each subtree checksum.
def Seal :=
  slice sealMulti 0 14 [0] = some [
    .call 0 "alloc::vec::Vec::<T>::new" [],
    .call 1 "sync::spin::Mutex::<T>::new" [.result 0],
    .call 2 "alloc::sync::Arc::<T>::new" [.result 1],
    cloned 3 (.input 4), cloned 4 (.result 2),
    .call 5 "tree_store::multimap_btree::DynamicCollection::<V>::fixed_width_with"
      [.input 3],
    Subtrees.tree 6 (.input 1) (.result 3) (.result 4) (.input 2) (.result 5),
    .call 7 PathMir.visitor.path [.result 6, .op sealValues.path
      [.input 4, .result 2, .input 3]], tried 8 7, arm 8 0,
    .call 34 PathMir.checksum.path [.result 6], .stopped 14] ∧
  slice sealValues 0 5 [] = some [.call 0 "alloc::vec::Vec::<T>::new" [],
    .call 1 "tree_store::btree_base::LeafPageMut::<'a>::accessor" [.input 2],
    .call 2 "tree_store::btree_base::LeafAccessor::<'a>::num_pairs" [.result 1],
    Subtrees.count 3 2, .stopped 5] ∧
  origins sealValues 0 5 [] [1, 2, 3, 4, 11] =
    some [.input 1, .input 2, .result 0, .result 1, .result 3] ∧
  cycle sealValues 5 [1, 0, 0] [1, 2, 3, 4, 11] (inspect 0) ∧
  cycle sealValues 5 [1, 1, 1, 0] [1, 2, 3, 4, 11] (dirty 0) ∧
  cycle sealValues 5 [1, 1, 1, 1, 0] [1, 2, 3, 4, 11] (dirty 1 ++ [
    cloned 21 (member 1 0), cloned 22 (member 1 1), width 23,
    Subtrees.tree 24 (just (.result 18)) (.result 21) (.result 22)
      (member 1 2) (.result 23),
    .call 25 PathMir.checksum.path [.result 24], tried 26 25, arm 26 0,
    .call 28 "core::option::Option::<T>::unwrap" [payload 26],
    push 51 (.input 3) (pair (payload 5) (.result 28)), .drop (.result 24)]) ∧
  slice sealValues 5 39 [0] = some [next 5 (.input 11), arm 5 0,
    into 9 (.input 3), .stopped 39] ∧
  origins sealValues 5 39 [0] [2, 64] = some [.input 2, .result 9] ∧
  cycle sealValues 39 [1] [2, 64] [next 39 (.input 64), arm 39 1,
    .call 41 "tree_store::multimap_btree::DynamicCollection::<V>::make_subtree_data"
      [component 39 1], deref 43 (.result 41),
    .call 44 TxMoveMir.leafValue.path [.input 2, component 39 0, .result 43],
    .drop (.result 41)]

def Inventory :=
  sites removeValue AllocationMir.conditional.path = [141] ∧
  sites dropSet AllocationMir.freeOwned.path = [19] ∧
  sites packData packChildren.path = [6] ∧
  sites packChildren packChildren.path = [90] ∧
  sites pack TxMoveMir.retire.path = [82] ∧
  sites packLeaves TxMoveMir.retire.path = [88] ∧
  sites packBranches TxMoveMir.retire.path = [130] ∧
  sites makeLeaf TxMoveMir.leaf.path = [8] ∧
  sites makeBranch TxMoveMir.branch.path = [17] ∧
  sites packBranches TxMoveMir.branch.path = [96] ∧
  sites sealValues AllocationMir.uncommitted.path = [19] ∧
  sites sealValues TxMoveMir.leafValue.path = [44]

def Law := Dispatch ∧ Rebuild ∧ Builders ∧ Retire ∧ Seal ∧ Inventory

end MVCC.PackSites
