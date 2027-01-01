-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiInsertSpec

namespace Ordered.Multimap.Code
open MultiFlow MultiMir

def removed := [Event.branch one 1] ++ change (sub count one) ++ [ok one]

def erase (i : Nat) := [borrow i 2,
  .call (i+1) "tree_store::btree::BtreeMut::<K, V>::remove" [outer, .result i],
  tried (i+2) (i+1), arm (i+2) 0]

def probe (miss : Nat) := [borrow 0 2,
  .call 1 "tree_store::btree::BtreeMut::<K, V>::get" [outer, .result 0],
  tried 2 1, arm 2 0, .call 208 "core::option::Option::<T>::is_none" [payload 2],
  .branch (.result 208) miss]

def MissingKey := Runs removeInner [0,1,1] (probe 1 ++ [.branch one 1, ok zero])

def current (tag : Nat) := probe 0 ++ [
  .call 10 "core::option::Option::<T>::unwrap" [payload 2], val 11 (.result 10),
  kind 12 11, arm 12 tag]

def find (hit : Nat) := current 0 ++ [
  .call 15 "tree_store::multimap_btree::DynamicCollection::<V>::as_inline" [.result 11],
  width 16, width 17, leaf 18 15 16 17, borrow 19 3, encode 20 (.result 19), asRef 21 20,
  .call 22 "tree_store::btree_base::LeafAccessor::<'a>::find_key" [.result 18, .result 21],
  arm 22 hit]

def MissingInline := Runs removeInner [0,0,0,0,0] (find 0 ++
  [drop 84 (.result 10), .branch zero 0, ok zero])

def foundInline (last : Nat) := find 1 ++
  [pairs 24 18, .branch (.op "Eq" [.result 24, one]) last]

def LastInline := Runs removeInner [0,0,0,1,1,0,1]
  (foundInline 1 ++ [drop 26 (.result 10)] ++ erase 27 ++ removed)

def keepLive := [1, 2, 20, 30, 44, 85, 93, 108]

def KeepTurn (keep : Bool) :=
  let b := if keep then 1 else 0
  Turn removeInner 55 [1,b] keepLive ([next 55 108, arm 55 1,
    .branch (.op "Ne" [payload 55, .input 44]) b] ++
    (if keep then copySlot 59 55 30 93 else []))

def Rebuild :=
  let n := sub (.result 24) one
  let len := sub (.result 35) (.result 39)
  let keys := sub (.result 46) (.result 39)
  origins removeInner 0 55 [0,0,0,1,0] keepLive = some [.input 1, .input 2,
    .result 10, .result 18, payload 22, .result 45, .result 52, .result 53] ∧
  (∀ b, KeepTurn b) ∧
  Runs removeInner [0,0,0,1,0,0,0,1] (foundInline 0 ++ [
    .call 35 "tree_store::btree_base::LeafAccessor::<'a>::length_of_pairs"
      [.result 18, zero, .result 24],
    .call 36 "tree_store::btree_base::LeafAccessor::<'a>::entry" [.result 18, payload 22],
    unwrap 37 36, .call 38 "tree_store::btree_base::EntryAccessor::<'a>::key" [.result 37],
    size 39 38, safe n, safe len, width 42, width 43,
    .call 44 "tree_store::btree_base::RawLeafBuilder::<'a>::required_bytes"
      [low n, low len, .result 42, .result 43],
    .call 45 "alloc::vec::from_elem" [zero, .result 44],
    .call 46 "tree_store::btree_base::LeafAccessor::<'a>::length_of_keys"
      [.result 18, zero, .result 24], safe keys, derefMut 48 (.result 45), safe n,
    width 50, width 51, .call 52 "tree_store::btree_base::RawLeafBuilder::<'a>::new"
      [.result 48, low n, .result 50, .result 51, low keys],
    .call 53 "core::iter::IntoIterator::into_iter" [.op "core::ops::Range" [zero, .result 24]],
    .call 55 "core::iter::Iterator::next" [.result 53], arm 55 0,
    drop 58 (.result 52), drop 67 (.result 10), deref 68 (.result 45)] ++
    publish 69 true 68 ++ removed)

def cut (miss : Nat) := current 1 ++ [root 14 11] ++ subtree 88 (just (.result 14)) ++
  [drop 93 (.result 10), borrow 94 3,
   .call 95 "tree_store::btree::BtreeMut::<K, V>::remove" [.result 92, .result 94],
   tried 96 95, arm 96 0, .call 98 "core::option::Option::<T>::is_none" [payload 96],
   .branch (.result 98) miss]

def MissingTree := Runs removeInner [0,0,1,0,1,0] (cut 1 ++ [.branch zero 0, ok zero])
def LastTree := Runs removeInner [0,0,1,0,0,0,0,1]
  (cut 0 ++ [header 213 92, arm 213 0] ++ erase 174 ++ removed)

def memory (i : Nat) := Event.call i "tree_store::page_store::base::Page::memory" [payload 106]

def page (tag : Nat) := cut 0 ++ [header 213 92, arm 213 1,
  .call 105 "tree_store::page_store::page_manager::PageAllocator::get_page"
    [allocator, component 213 0, hint], tried 106 105, arm 106 0, memory 215,
  .check (.op "Lt" [zero, .op "PtrMetadata" [.result 215]]) true,
  .branch (.index (.result 215) zero) tag]

def rootLeaf (small : Nat) := page 1 ++ [memory 115, width 116, width 117, leaf 118 115 116 117,
  .call 119 "tree_store::btree_base::LeafAccessor::<'a>::total_length" [.result 118]] ++
  half 119 120 small

-- Copy exactly the used prefix of the replacement leaf and install it
-- before relinquishing the very same root. A branch cannot take this path.
def Collapse := Runs removeInner [0,0,1,0,0,1,0,1,1,0,0,1]
  (rootLeaf 1 ++ [memory 123, .call 124 "core::ops::Index::index"
    [.result 123, .op "core::ops::RangeTo" [.result 119]]] ++ publish 125 true 124 ++
    [drop 216 (payload 106), deref 136 (member 1 3), locked 137 (.result 136),
     .call 138 "core::result::Result::<T, E>::unwrap" [.result 137],
     deref 139 (member 1 4), derefMut 140 (.result 138),
     .call 141 "tree_store::page_store::page_manager::PageAllocator::conditional_free"
       [allocator, component 213 0, .result 139, .result 140], .branch zero 0] ++ removed)

def keepHeader (i : Nat) (n : Value) := Event.call i "tree_store::btree_base::BtreeHeader::new"
  [component 213 0, component 213 1, n]

def LargeLeaf := Runs removeInner [0,0,1,0,0,1,0,1,0,0,1,1]
  (rootLeaf 0 ++ [pairs 145 118, keepHeader 146 (.op "Cast(IntToInt)" [.result 145])] ++
    publish 147 false 146 ++ [.branch one 1] ++ removed)

def Branch := Runs removeInner [0,0,1,0,0,1,0,2,0,1,1]
  (page 2 ++ [keepHeader 114 (component 213 2)] ++
    publish 160 false 114 ++ [.branch one 1] ++ removed)

def howMany (i j : Nat) := Event.call i
  "tree_store::multimap_btree::DynamicCollection::<V>::get_num_values" [.result j]

def taken := component 2 0

def takeGroup (b : Nat) := erase 0 ++ [.branch (.tag (payload 2)) 1,
  .call 9 "alloc::vec::Vec::<T>::new" [], val 10 taken, kind 11 10, arm 11 b, .branch (.lit b) b]

def detach := [val 34 taken, howMany 35 34] ++ change (sub count (.result 35)) ++
  [cloned 37 (member 1 3), cloned 38 (member 1 4), guard 39, cloned 40 allocator,
   .call 41 fromCollectionFreeOnDrop.path [taken, .result 9, .result 37, .result 38,
     .result 39, .result 40], tried 42 41, arm 42 0, ok (payload 42)]

def decode (b : Nat) := [val 0 (.input 1), howMany 1 0, val 2 (.input 1), kind 3 2, arm 3 b]

def TakeMissing := Runs removeAll [0,0,0] (erase 0 ++ [.branch (.tag (payload 2)) 0,
  resolver 67 allocator,
  cursor 47 "multimap_table::MultimapTable::<'_, K, V>::remove_all::<'_, impl Borrow<K::SelfType<'a>>>::promoted[0]"
    absent (.result 67), tried 48 47, arm 48 0, guard 50, missing 53 48 50, ok (.result 53)])

def TakeInline := Runs removeAll [0,1,0,0,0] (takeGroup 0 ++ detach) ∧
  Runs fromCollectionFreeOnDrop [0,1,1,1,1,0] (decode 0 ++ [width 7, width 8,
    .call 9 "multimap_table::LeafKeyIter::<'a, V>::new" [.input 1, .result 7, .result 8],
    .call 10 "multimap_table::MultimapValue::<'a, V>::new_inline" [.result 9, .input 5],
    .branch one 1, .branch one 1, .branch one 1, .branch one 1, .branch zero 0, ok (.result 10)])

def TakeTree :=
  origins removeAll 0 23 [0,1,1,1] [1,17,18,39] = some [.input 1, taken, .result 9, .result 21] ∧
  Turn removeAll 23 [1,0] [1,17,18,39] [next 23 39, arm 23 1,
    .call 25 "core::ops::Try::branch" [payload 23], arm 25 0,
    .call 28 "alloc::vec::Vec::<T, A>::push" [.input 18, payload 25]] ∧
  Runs removeAll [0,1,1,1,0,0] (takeGroup 1 ++ [val 16 taken, root 17 16, width 18,
    resolver 19 allocator, .call 20 "tree_store::btree_iters::AllPageNumbersBtreeIter::new"
      [payload 17, .result 18, .result 19, hint],
    .call 21 "core::iter::IntoIterator::into_iter" [.result 20],
    .call 23 "core::iter::Iterator::next" [.result 21], arm 23 0] ++ detach) ∧
  Runs fromCollectionFreeOnDrop [1,0,0,0,0,0,1] (decode 1 ++ [val 6 (.input 1),
    root 12 6, resolver 13 (.input 6),
    cursor 14 "multimap_table::MultimapValue::<'_, V>::from_collection_free_on_drop::promoted[0]"
      (just (payload 12)) (.result 13), tried 15 14, arm 15 0,
    .call 32 newSubtreeFreeOnDrop.path
      [payload 15, .result 1, .input 3, .input 4, .input 2, .input 5, .input 6],
    .branch zero 0, .branch zero 0, .branch zero 0, .branch zero 0, .branch one 1,
    ok (.result 32)]) ∧
  Runs newSubtreeFreeOnDrop [] [.call 0 "alloc::boxed::Box::<T>::new" [.input 1],
    .returned (.op "multimap_table::MultimapValue"
      [just (.op "multimap_table::ValueIterState::Subtree" [.result 0]), .input 2,
       just (.input 3), .input 4, .input 5, .input 6, just (.input 7), marker])]

end Ordered.Multimap.Code
