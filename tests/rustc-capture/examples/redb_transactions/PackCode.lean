-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Subtrees
import PackMir

namespace MVCC.PackCode
open Flow PackMir EditCode
open PathCode (child getPage into next somePage)
open MoveCode (ignore)

def add (x y : Value) := Value.op "AddWithOverflow" [x, y]
def succ (x : Value) := add x (.lit 1)

def small (b : Nat) :=
  Event.branch (.op "Lt" [.result 48, .op "Div" [.result 49, .lit 2]]) b

def sizeLimit := [
  Event.call 52 "core::convert::TryFrom::try_from" [.input 69],
  .call 53 "core::result::Result::<T, E>::is_ok" [.result 52]]

def inlineGuard := [
  Event.call 23 "core::option::Option::<T>::unwrap" [payload 17],
  .call 28 "tree_store::btree_base::AccessGuard::<'a, V>::value" [.result 23],
  .call 29 "tree_store::multimap_btree::DynamicCollection::<V>::as_inline"
    [.result 28], width 30, width 31,
  .call 32 "tree_store::btree_base::LeafAccessor::<'a>::new"
    [.result 29, .result 30, .result 31],
  .call 36 "tree_store::btree_base::LeafAccessor::<'a>::num_pairs" [.result 32],
  .stopped 48]

def bytes := [
  Event.call 48 "tree_store::btree_base::RawLeafBuilder::<'a>::required_bytes"
    [.input 89, .input 90, .input 91, .input 92],
  .call 49 "tree_store::page_store::page_manager::PageAllocator::get_page_size"
    [member 1 6], .check (.op "Eq" [.lit 2, .lit 0]) false]

def embedded := Value.input 51

def promote := [length 102 embedded, deref 103 (member 1 4),
  alloc 104 (member 1 6) (.result 102) (.result 103), tried 105 104]

def converted := [
  mutBytes 272 (payload 105), length 110 embedded,
  .call 111 "core::ops::IndexMut::index_mut"
    [.result 272, .op "core::ops::RangeTo" [.result 110]],
  copy 112 (.result 111) embedded, number 113 (payload 105),
  drop 114 (payload 105), drop 115 (.input 44),
  .call 116 "tree_store::btree_base::BtreeHeader::new"
    [.result 113, deferred, .op "Cast(IntToInt)" [.input 67]],
  .call 117 "transactions::WriteTransaction::transaction_guard" [member 1 2],
  cloned 118 (member 1 6), cloned 119 (member 1 3), cloned 120 (member 1 4),
  .call 121 "tree_store::btree::BtreeMut::<K, V>::new"
    [just (.result 116), .result 117, .result 118, .result 119, .result 120]]

def borrow (i j : Nat) :=
  Event.call i "core::borrow::Borrow::borrow" [.input j]

def emptyValue := Value.name
  "multimap_table::MultimapTable::<'_, K, V>::insert_inner::<'_, '_, impl Borrow<K::SelfType<'k>>, impl Borrow<V::SelfType<'v>>>::promoted[3]"

def reinsert :=
  let same := pair (.result 126) (.input 60)
  [borrow 122 3, .call 123 PathMir.treeInsert.path
    [.result 121, .result 122, emptyValue], tried 124 123, arm 124 0,
   .call 126 "core::option::Option::<T>::is_some" [payload 124],
   .drop (payload 124), .branch (.op "Eq" [.field same 0, .field same 1]) 1,
   .call 130 "tree_store::btree::BtreeMut::<K, V>::get_root" [.result 121],
   somePage 132 130,
   .call 133 "tree_store::multimap_btree::DynamicCollection::<V>::make_subtree_data"
     [.result 132], borrow 134 2, deref 135 (.result 133),
   .call 136 "tree_store::multimap_btree::DynamicCollection::<V>::new" [.result 135],
   .call 137 PathMir.treeInsert.path [member 1 5, .result 134, .result 136],
   tried 138 137, arm 138 0, .drop (payload 138), .drop (.result 133),
   .drop (.result 121), .stopped 146]

-- The half-page threshold and the u16 count limit select the same
-- allocation. Only the prefix containing the inline leaf is initialized
-- by the copy. Release both borrows before inserting through the subtree.
def Promotion :=
  sectionEvents insertValue 0 48 [0, 0, 1, 0, 0]
    [23, 28, 29, 30, 31, 32, 36] = some inlineGuard ∧
  origins insertValue 0 48 [0, 0, 1, 0, 0] [1, 69, 89, 90, 91, 92] =
    some [.input 1, .field (succ (.result 36)) 0, .field (succ (.result 36)) 0,
      .field (add (.result 39) (.result 40)) 0, .result 46, .result 47] ∧
  slice insertValue 48 102 [0] = some (bytes ++ [small 0, .stopped 102]) ∧
  slice insertValue 48 102 [1, 0] = some (bytes ++ [small 1] ++ sizeLimit ++
    [.branch (.result 53) 0, .stopped 102]) ∧
  slice insertValue 48 55 [1, 1] = some (bytes ++ [small 1] ++ sizeLimit ++
    [.branch (.result 53) 1, .stopped 55]) ∧
  (∀ ds, ds = [0] ∨ ds = [1, 0] →
    origins insertValue 0 102 ([0, 0, 1, 0, 0] ++ ds) [1, 2, 3, 44, 51, 60, 67, 479] =
      some [.input 1, .input 2, .input 3, .result 23, .result 29,
        field 33 1, .result 36, .lit 1]) ∧
  slice insertValue 102 146 [0, 0, 1, 0] =
    some (promote ++ [arm 105 0] ++ converted ++ reinsert) ∧
  resume insertValue none (.next 102 .input [1, 1] id) =
    some (promote ++ [arm 105 1, errorExit 108 105, .branch (.input 479) 1,
      .drop (.input 44), .drop (.input 4), .drop (.input 3), .drop (.input 2),
      .returned (.result 108)])

def read (tag : Nat) :=
  [Event.branch (.op "Gt" [.input 2, .name "tree_store::btree_base::MAX_BTREE_DEPTH"]) 0,
   getPage 3 (.input 5) (.input 1), tried 4 3, arm 4 0, ignore 144,
   .call 10 "tree_store::btree_base::PageType::from_page" [payload 4],
   tried 11 10, arm 11 0, .branch (.tag (payload 11)) tag]

def incoming := [1, 2, 3, 4, 5, 6, 7]
def original := incoming ++ [16, 27]
def source := incoming.map Value.input ++ [payload 4, .result 144]
def leafWalk := original ++ [40, 42, 48, 54]
def branchWalk := original ++ [155, 159, 165]

def Scan :=
  slice packChildren 0 24 [0, 0, 0, 0] = some (read 0 ++ [
    .call 17 "tree_store::multimap_btree::UntypedDynamicCollection::fixed_width_with"
      [.input 4], memory 18 (payload 4),
    .call 19 "tree_store::btree_base::LeafAccessor::<'a>::new"
      [.result 18, .input 3, .result 17],
    .call 20 "alloc::vec::Vec::<T>::new" [],
    .call 21 "tree_store::btree_base::LeafAccessor::<'a>::num_pairs" [.result 19],
    Subtrees.count 22 21, .stopped 24]) ∧
  origins packChildren 0 24 [0, 0, 0, 0] leafWalk =
    some (source ++ [.result 17, .result 19, .result 20, .result 22]) ∧
  slice packChildren 0 82 [0, 0, 0, 1] = some (read 1 ++ [
    .call 16 "tree_store::btree_base::BranchAccessor::<'b, T>::new"
      [payload 4, .input 3],
    .call 78 "alloc::vec::Vec::<T>::new" [],
    .call 79 "tree_store::btree_base::BranchAccessor::<'b, T>::count_children"
      [.result 16], Subtrees.count 80 79, .stopped 82]) ∧
  origins packChildren 0 82 [0, 0, 0, 1] branchWalk =
    some (source ++ [.result 16, .result 78, .result 80])

-- Keep the original page, shared allocator, queue, budget and iterator
-- bindings across recursive calls. A changed child contributes its slot
-- and replacement to the vector, before this node acquires any PageMut.
def cycle (b : Body) (head : Nat) (ds locals : List Nat) (body : List Event) :=
  turn b head ds = some (body ++ [.stopped head]) ∧
  turnOrigins b head ds locals = some (locals.map Value.input)

def loop := cycle packChildren

def budget (i it b : Nat) :=
  [next i (.input it), arm i 1, .branch (.op "Eq" [.input 7, .lit 0]) b]

def entry (b : Nat) := budget 24 54 0 ++ [
  .call 29 "tree_store::btree_base::LeafAccessor::<'a>::entry" [.input 42, payload 24],
  somePage 30 29,
  .call 31 "tree_store::btree_base::EntryAccessor::<'a>::value" [.result 30],
  .call 32 "tree_store::multimap_btree::UntypedDynamicCollection::from_bytes" [.result 31],
  .call 33 "tree_store::multimap_btree::UntypedDynamicCollection::collection_type"
    [.result 32], arm 33 b, .branch (.lit b) b]

def nested (b : Nat) := entry 1 ++ [
  .call 38 "tree_store::multimap_btree::UntypedDynamicCollection::as_subtree" [.result 32],
  width 39, .call 40 packTree.path [.input 5, .input 6, .result 38, .input 4,
    .result 39, .input 7], tried 41 40, arm 41 0, .branch (.tag (payload 41)) b]

def descend (b : Nat) := budget 82 165 0 ++ [
  child 87 (.input 155) (payload 82), somePage 88 87,
  .check (.field (succ (.input 2)) 1) false,
  .call 90 packChildren.path [.result 88, .field (succ (.input 2)) 0,
    .input 3, .input 4, .input 5, .input 6, .input 7],
  tried 91 90, arm 91 0, .branch (.tag (payload 91)) b]

def stop (i it j : Nat) (live : List Nat) :=
  slice packChildren i j [0] = some [next i (.input it), arm i 0, .stopped j] ∧
  slice packChildren i j [1, 1] = some (budget i it 1 ++ [.stopped j]) ∧
  origins packChildren i j [0] live = some (live.map Value.input) ∧
  origins packChildren i j [1, 1] live = some (live.map Value.input)

def Collect :=
  loop 24 [1, 0, 0, 0] leafWalk (entry 0) ∧
  loop 24 [1, 0, 1, 1, 0, 0] leafWalk (nested 0) ∧
  loop 24 [1, 0, 1, 1, 0, 1] leafWalk (nested 1 ++ [
    .call 46 "tree_store::multimap_btree::UntypedDynamicCollection::make_subtree_data"
      [component 41 0], push 47 (.input 48) (pair (payload 24) (.result 46))]) ∧
  stop 24 54 52 (original ++ [40, 48]) ∧
  loop 82 [1, 0, 0, 0] branchWalk (descend 0) ∧
  loop 82 [1, 0, 0, 1] branchWalk (descend 1 ++ [
    push 96 (.input 159) (pair (payload 82) (component 91 0))]) ∧
  stop 82 165 99 (original ++ [159])

def empty (i changes b : Nat) :=
  [Event.call i "alloc::vec::Vec::<T, A>::is_empty" [.input changes],
    .branch (.result i) b]

def cleanup (changes : Nat) (ret : Event) :=
  [Event.drop (.input changes), .drop (.input 27), .drop (.input 16), ret]

def leafRequest := empty 52 48 0 ++ [memory 55 (.input 16), length 56 (.result 55),
  alloc 57 (.input 5) (.result 56) (.input 27), tried 58 57]

def branchRequest := empty 99 159 0 ++ [memory 102 (.input 16), length 103 (.result 102),
  alloc 104 (.input 5) (.result 103) (.input 27), tried 105 104]

def Skip :=
  resume packChildren none (.next 52 .input [1] id) =
    some (empty 52 48 1 ++ cleanup 48 (ok nothing)) ∧
  resume packChildren none (.next 99 .input [1] id) =
    some (empty 99 159 1 ++ cleanup 159 (ok nothing)) ∧
  resume packChildren none (.next 52 .input [0, 1] id) =
    some (leafRequest ++ [arm 58 1, errorExit 61 58] ++
      cleanup 48 (.returned (.result 61))) ∧
  resume packChildren none (.next 99 .input [0, 1] id) =
    some (branchRequest ++ [arm 105 1, errorExit 108 105] ++
      cleanup 159 (.returned (.result 108)))

def live := [1, 5, 6, 7, 16, 27]
def leafEdit := live ++ [130, 132, 139]
def branchEdit := live ++ [209, 231, 238]

-- The source is still borrowed at the two memory() calls. Check the
-- whole-page copy and all subsequent rewrites against a single grant.
def Leaf :=
  slice packChildren 52 69 [0, 0] = some (leafRequest ++ [arm 58 0,
    mutBytes 148 (payload 58), memory 63 (.input 16),
    copy 64 (.result 148) (.result 63), number 65 (payload 58),
    .call 66 "tree_store::btree_base::LeafPageMut::<'a>::new"
      [payload 58, .input 3, .input 40], into 67 (.input 48), .stopped 69]) ∧
  origins packChildren 52 69 [0, 0] leafEdit =
    some (live.map Value.input ++ [.result 65, .result 66, .result 67]) ∧
  loop 69 [1] leafEdit [next 69 (.input 139), arm 69 1, deref 71 (component 69 1),
    .call 73 TxMoveMir.leafValue.path [.input 132, component 69 0, .result 71],
    .drop (component 69 1)] ∧
  slice packChildren 69 124 [0] = some [next 69 (.input 139), arm 69 0,
    .drop (.input 139), .drop (.input 132), .stopped 124] ∧
  origins packChildren 69 124 [0] (live ++ [28]) =
    some (live.map Value.input ++ [.input 130])

def Branch :=
  slice packChildren 99 116 [0, 0] = some (branchRequest ++ [arm 105 0,
    mutBytes 154 (payload 105), memory 110 (.input 16),
    copy 111 (.result 154) (.result 110),
    mutBytes 112 (payload 105), openBranch 113 (.result 112),
    into 114 (.input 159), .stopped 116]) ∧
  origins packChildren 99 116 [0, 0] branchEdit =
    some (live.map Value.input ++ [payload 105, .result 113, .result 114]) ∧
  loop 116 [1] branchEdit [next 116 (.input 238), arm 116 1,
    redirect 118 (.input 231) (component 116 0) (component 116 1) deferred] ∧
  slice packChildren 116 124 [0] = some [next 116 (.input 238), arm 116 0,
    .drop (.input 238), number 121 (.input 209), .drop (.input 209), .stopped 124] ∧
  origins packChildren 116 124 [0] (live ++ [28]) =
    some (live.map Value.input ++ [.result 121])

def retire (b : Nat) := [drop 155 (.input 16),
  .call 125 AllocationMir.freeOwned.path [.input 5, .input 1, .input 27],
  .branch (.result 125) b]

def finish := [Event.call 134 "core::num::<impl usize>::saturating_sub"
  [.input 7, .lit 1], .store (.input 7) (.result 134), .drop (.input 27),
  ok (just (.input 28))]

def Release :=
  resume packChildren none (.next 124 .input [1] id) = some (retire 1 ++ finish) ∧
  resume packChildren none (.next 124 .input [0] id) = some (retire 0 ++ [
    locked 128 (.input 6), unwrap 129 128, derefMut 130 (.result 129),
    push 131 (.result 130) (.input 1), .drop (.result 129)] ++ finish)

-- Enumerate every direct write in these bodies. The other store in
-- insert_inner updates the logical count, and the one in pack_subtrees
-- decrements the shared budget. No path borrows an existing page mutably.
def Inventory :=
  sites insertValue AllocationMir.allocate.path = [104] ∧
  sites insertValue AllocationMir.mutable.path = [] ∧
  sites insertValue mutName = [272] ∧ stores insertValue = [239] ∧
  sites packChildren AllocationMir.allocate.path = [57, 104] ∧
  sites packChildren AllocationMir.mutable.path = [] ∧
  sites packChildren mutName = [112, 148, 154] ∧ stores packChildren = [135] ∧
  sites packChildren TxMoveMir.leafValue.path = [73] ∧
  sites packChildren "tree_store::btree_base::BranchMutator::<'b>::write_child_page"
    = [118] ∧ sites packChildren AllocationMir.freeOwned.path = [125]

def Law := Promotion ∧ Scan ∧ Collect ∧ Skip ∧ Leaf ∧ Branch ∧ Release ∧ Inventory

end MVCC.PackCode
