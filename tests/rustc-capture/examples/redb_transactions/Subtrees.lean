-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MoveCode

namespace MVCC.Subtrees
open Flow TxMoveMir EditCode
open PathCode (child getPage into next somePage)
open MoveCode (checked first ignore)

def readHeader (b : Nat) :=
  [Event.call 0 "tree_store::table_tree_base::InternalTableDefinition::private_get_root"
    [.input 1], .branch (.tag (.input 1)) b]

def tree (i : Nat) (root allocator queue key value : Value) :=
  Event.call i "tree_store::btree::UntypedBtreeMut::new"
    [root, allocator, queue, key, value]

def untyped (root : Value) := [
  Event.call 16 "tree_store::table_tree_base::InternalTableDefinition::private_get_fixed_key_size"
    [.input 1],
  .call 17 "tree_store::table_tree_base::InternalTableDefinition::private_get_fixed_value_size"
    [.input 1],
  tree 18 root (.input 2) (.input 3) (.result 16) (.result 17),
  .call 19 relocateUntyped.path [.result 18, .input 4], tried 20 19, .stopped 21]

def header := Value.field (member 1 0) 0

def getRoot (i : Nat) (x : Value) :=
  Event.call i "tree_store::btree::UntypedBtreeMut::get_root" [x]

def compare (i : Nat) (x y : Value) := Event.call i "core::cmp::PartialEq::ne" [x, y]

-- The directory traversal supplies the same map to the per-entry
-- dispatcher and to the final move of the directory. A multimap also
-- walks its nested collections before the ordinary relocation call.
def Dispatch :=
  slice moveContents 0 21 [0] = some (readHeader 0 ++ untyped (member 1 0)) ∧
  slice moveContents 0 21 [1, 0] =
    some (readHeader 1 ++ [.branch (.tag (member 1 0)) 0] ++ untyped nothing) ∧
  slice moveContents 0 21 [1, 1, 0] = some (readHeader 1 ++ [
    .branch (.tag (member 1 0)) 1, cloned 5 (.input 2), cloned 6 (.input 3),
    .call 7 moveMulti.path [pair (.field header 0) (.field header 1),
      member 1 2, member 1 3, .result 5, .result 6, .input 4],
    tried 8 7, arm 8 0,
    .call 39 "tree_store::btree_base::BtreeHeader::new"
      [component 8 0, component 8 1, .field header 2]] ++ untyped (just (.result 39))) ∧
  (∀ ds, ds = [0] ∨ ds = [1, 0] ∨ ds = [1, 1, 0] →
    origins moveContents 0 21 ds [1, 5, 39, 48] =
      some [.input 1, .result 0, .result 18, .result 20]) ∧
  resume moveContents none (.next 21 .input [0, 1] id) = some [
    .branch (.tag (.input 48)) 0, getRoot 40 (.input 39),
    compare 25 (.result 40) (.input 5), .branch (.result 25) 1,
    getRoot 27 (.input 39),
    .call 28 "tree_store::table_tree_base::InternalTableDefinition::get_length" [.input 1],
    .call 29 "tree_store::table_tree_base::InternalTableDefinition::set_header"
      [.input 1, .result 27, .result 28], getRoot 30 (.input 39), .drop (.input 39),
    ok (.result 30)]

def lookup (b : Nat) :=
  [getPage 0 (.input 4) (member 1 0), tried 1 0, arm 1 0,
   .call 117 "alloc::collections::BTreeMap::<K, V, A>::get" [.input 6, member 1 0],
   arm 117 b]

def copied (kind : Nat) := lookup 1 ++ [
  writable 8 (.input 4) (payload 117), tried 9 8, arm 9 0,
  number 118 (payload 9), mutBytes 15 (payload 9), memory 16 (payload 1),
  copy 17 (.result 15) (.result 16), memory 18 (payload 1),
  checked (.result 18), .branch (first 18) kind]

def fixed (i : Nat) :=
  Event.call i "tree_store::multimap_btree::UntypedDynamicCollection::fixed_width_with"
    [.input 3]

def count (i n : Nat) := into i (.op "core::ops::Range" [.lit 0, .result n])

def live := [2, 3, 4, 5, 6, 7, 18, 36, 204]
def values (flag : Nat) :=
  [Value.input 2, .input 3, .input 4, .input 5, .input 6, payload 1,
   payload 9, .result 118, .lit flag]

def Copy :=
  trace moveMulti [0, 0] = some (lookup 0 ++ [
    .drop (payload 1), .drop (.input 5), .drop (.input 4), ok (.input 1)]) ∧
  slice moveMulti 0 31 [0, 1, 0, 1] = some (copied 1 ++ [fixed 23,
    .call 24 "tree_store::btree_base::LeafPageMut::<'a>::new"
      [payload 9, .input 2, .result 23], memory 25 (payload 1), fixed 26,
    .call 27 "tree_store::btree_base::LeafAccessor::<'a>::new"
      [.result 25, .input 2, .result 26],
    .call 28 "tree_store::btree_base::LeafAccessor::<'a>::num_pairs" [.result 27],
    count 29 28, .stopped 31]) ∧
  origins moveMulti 0 31 [0, 1, 0, 1] (live ++ [51, 56, 67]) =
    some (values 0 ++ [.result 24, .result 27, .result 29]) ∧
  slice moveMulti 0 75 [0, 1, 0, 2] = some (copied 2 ++ [
    .call 22 "tree_store::btree_base::BranchAccessor::<'b, T>::new" [payload 1, .input 2],
    mutBytes 70 (payload 9), openBranch 71 (.result 70),
    .call 72 "tree_store::btree_base::BranchAccessor::<'b, T>::count_children" [.result 22],
    count 73 72, .stopped 75]) ∧
  origins moveMulti 0 75 [0, 1, 0, 2] (live ++ [126, 130, 138]) =
    some (values 1 ++ [.result 22, .result 71, .result 73])

def entry (b : Nat) := [next 31 (.input 67), arm 31 1,
  .call 33 "tree_store::btree_base::LeafAccessor::<'a>::entry" [.input 56, payload 31],
  somePage 35 33,
  .call 36 "tree_store::btree_base::EntryAccessor::<'a>::value" [.result 35],
  .call 37 "tree_store::multimap_btree::UntypedDynamicCollection::from_bytes" [.result 36],
  .call 38 "tree_store::multimap_btree::UntypedDynamicCollection::collection_type" [.result 37],
  arm 38 b, .branch (.lit b) b]

def subtree (b : Nat) := entry 1 ++ [
  .call 43 "tree_store::multimap_btree::UntypedDynamicCollection::as_subtree" [.result 37],
  cloned 44 (.input 4), cloned 45 (.input 5), width 46,
  tree 47 (just (.result 43)) (.result 44) (.result 45) (.input 3) (.result 46),
  .call 48 relocateUntyped.path [.result 47, .input 6], tried 49 48, arm 49 0,
  getRoot 119 (.result 47), somePage 54 119,
  compare 55 (.result 43) (.result 54), .branch (.result 55) b]

-- Check that an iteration preserves the allocator, queue, map, source,
-- destination, accessor and iterator bindings at its back edge.
def loop (head : Nat) (ds locals : List Nat) (body : List Event) :=
  match run moveMulti (some head) (step moveMulti none head .input ds id) with
  | .done log env => log = body ++ [Event.stopped head] ∧
    (live ++ locals).map env = (live ++ locals).map Value.input
  | _ => False

def Leaf :=
  loop 31 [1, 0, 0] [51, 56, 67] (entry 0) ∧
  loop 31 [1, 1, 1, 0, 0] [51, 56, 67] (subtree 0 ++ [.drop (.result 47)]) ∧
  loop 31 [1, 1, 1, 0, 1] [51, 56, 67] (subtree 1 ++ [
    getRoot 57 (.result 47), somePage 58 57,
    .call 59 "tree_store::multimap_btree::UntypedDynamicCollection::make_subtree_data"
      [.result 58], deref 60 (.result 59),
    .call 61 leafValue.path [.input 51, payload 31, .result 60],
    .drop (.result 59), .drop (.result 47)]) ∧
  slice moveMulti 31 93 [0] = some [
    next 31 (.input 67), arm 31 0, .drop (.input 51), .stopped 93] ∧
  origins moveMulti 31 93 [0] live = some (live.map Value.input)

def visit (b : Nat) := [next 75 (.input 138), arm 75 1,
  child 77 (.input 126) (payload 75), arm 77 b]

def Branch :=
  loop 75 [1, 0] [126, 130, 138] (visit 0) ∧
  loop 75 [1, 1, 0] [126, 130, 138] (visit 1 ++ [
    .call 80 "tree_store::btree_base::BranchAccessor::<'b, T>::child_checksum"
      [.input 126, payload 75], somePage 81 80, cloned 82 (.input 4), cloned 83 (.input 5),
    .call 84 moveMulti.path [pair (payload 77) (.result 81), .input 2, .input 3,
      .result 82, .result 83, .input 6], tried 85 84, arm 85 0,
    redirect 120 (.input 130) (payload 75) (component 85 0) (component 85 1)]) ∧
  slice moveMulti 75 93 [0] = some [next 75 (.input 138), arm 75 0, .stopped 93] ∧
  origins moveMulti 75 93 [0] live = some (live.map Value.input)

def finish (b : Nat) := [number 93 (.input 7), drop 94 (.input 7), ignore 95,
  .call 96 AllocationMir.freeOwned.path [.input 4, .result 93, .result 95],
  .branch (.result 96) b]

def Release :=
  slice moveMulti 93 106 [0] = some (finish 0 ++ [
    deref 99 (.input 5), locked 100 (.result 99), unwrap 101 100,
    derefMut 102 (.result 101), push 103 (.result 102) (.result 93),
    .drop (.result 101), .stopped 106]) ∧
  slice moveMulti 93 106 [1] = some (finish 1 ++ [.stopped 106]) ∧
  ∀ b : Bool, origins moveMulti 93 106 [Slots.bit b] [18, 36, 185, 204] =
    some [.input 18, .input 36, .result 95, .input 204] ∧
    ∀ hasPage : Bool, resume moveMulti none (.next 106 .input [Slots.bit hasPage] id) =
      some ([Event.drop (.input 185), .branch (.input 204) (Slots.bit hasPage)] ++
        (if hasPage then [Event.drop (.input 18)] else []) ++
        [Event.drop (.input 5), .drop (.input 4), ok (pair (.input 36) deferred)])

def Inventory :=
  sites moveContents moveMulti.path = [7] ∧ sites moveContents relocateUntyped.path = [19] ∧
  sites moveMulti AllocationMir.mutable.path = [8] ∧ sites moveMulti mutName = [15, 70] ∧
  sites moveMulti leafValue.path = [61] ∧ sites moveMulti moveMulti.path = [84] ∧
  sites moveMulti AllocationMir.freeOwned.path = [96]

def Law := Dispatch ∧ Copy ∧ Leaf ∧ Branch ∧ Release ∧ Inventory

end MVCC.Subtrees
