-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiCallSpec

namespace Ordered.Multimap.Code
open MultiFlow MultiMir

-- The public answer is the presence bit *before* the call. In particular
-- a subtree hit republishes the root but must not increment the count.
def inserted (hit : Bool) (answer : Value) :=
  if hit then [Event.branch answer 1, ok answer]
  else [Event.branch answer 0] ++ change (add count one) ++ [ok answer]

def search (present : Nat) := [borrow 0 3, encode 1 (.result 0), asRef 2 1,
  borrow 3 2, encode 4 (.result 3), asRef 5 4, size 6 5, size 8 2,
  .call 9 "tree_store::btree_base::check_entry_lengths" [.result 6, .result 8],
  tried 10 9, arm 10 0, borrow 269 2,
  .call 16 "tree_store::btree::BtreeMut::<K, V>::get" [outer, .result 269],
  tried 17 16, arm 17 0, .call 270 "core::option::Option::<T>::is_some" [payload 17],
  .branch (.result 270) present]

def existing (tag : Nat) := search 1 ++ [
  .call 23 "core::option::Option::<T>::unwrap" [payload 17], val 24 (.result 23),
  kind 25 24, arm 25 tag]

def unitAt (i : String) := Value.name
  ("multimap_table::MultimapTable::<'_, K, V>::insert_inner::<'_, '_, impl Borrow<K::SelfType<'k>>, impl Borrow<V::SelfType<'v>>>::promoted[" ++ i ++ "]")

def newMember (i : Nat) (builder : Value) (promoted : String) (value : Value) :=
  [encode i (unitAt promoted), asRef (i+1) i, append (i+2) builder value (.result (i+1))]

def put (i j : Nat) (promoted : String) := [borrow i 3,
  .call (i+1) "tree_store::btree::BtreeMut::<K, V>::insert"
    [.result j, .result i, unitAt promoted], tried (i+2) (i+1), arm (i+2) 0]

def header (i j : Nat) := Event.call i "tree_store::btree::BtreeMut::<K, V>::get_root" [.result j]

def singleton (small : Nat) := search 0 ++ [drop 177 (payload 17), size 178 2,
  width 179, width 180,
  .call 181 "tree_store::btree_base::RawLeafBuilder::<'a>::required_bytes"
    [one, .result 178, .result 179, .result 180]] ++ half 181 182 small

def FirstInline := Runs insertInner [0,0,0,1,0,0] (singleton 1 ++ [
  .call 185 "alloc::vec::from_elem" [zero, .result 181], derefMut 186 (.result 185),
  width 187, width 188, size 189 2,
  .call 190 "tree_store::btree_base::RawLeafBuilder::<'a>::new"
    [.result 186, one, .result 187, .result 188, .result 189]] ++
  newMember 191 (.result 190) "4" (.result 2) ++
  [drop 194 (.result 190), deref 195 (.result 185)] ++
  publish 196 true 195 ++ inserted false zero)

def FirstTree := Runs insertInner [0,0,0,0,0,0,0] (singleton 0 ++ subtree 209 absent ++
  put 214 213 "5" ++ [header 280 213, unwrap 222 280] ++
  publish 223 false 222 ++ inserted false zero)

def TreeInsert (hit : Bool) := Runs insertInner [0,0,1,1,0,0,if hit then 1 else 0]
  (existing 1 ++ [val 27 (.result 23), root 147 27] ++ subtree 148 (just (.result 147)) ++
    [drop 153 (.result 23)] ++ put 154 152 "0" ++
    [.call 158 "core::option::Option::<T>::is_some" [payload 156],
     header 276 152, unwrap 162 276] ++ publish 163 false 162 ++ inserted hit (.result 158))

def position (hit : Nat) := existing 0 ++ [val 28 (.result 23),
  .call 29 "tree_store::multimap_btree::DynamicCollection::<V>::as_inline" [.result 28],
  width 30, width 31, leaf 32 29 30 31,
  .call 33 "tree_store::btree_base::LeafAccessor::<'a>::position" [.result 32, .result 2],
  .branch (field 33 1) hit]

def Duplicate := Runs insertInner [0,0,1,0,1,1] (position 1 ++ [.branch one 1, ok one])

def increased := add (.result 36) one
def pairBytes := add (.result 39) (.result 40)
def keyBytes := add (.result 43) (.result 44)

def room (small : Nat) := position 0 ++ [pairs 36 32, safe increased, pairs 38 32,
  .call 39 "tree_store::btree_base::LeafAccessor::<'a>::length_of_pairs"
    [.result 32, zero, .result 38], size 40 2, safe pairBytes, pairs 42 32,
  .call 43 "tree_store::btree_base::LeafAccessor::<'a>::length_of_keys"
    [.result 32, zero, .result 42], size 44 2, safe keyBytes, width 46, width 47,
  .call 48 "tree_store::btree_base::RawLeafBuilder::<'a>::required_bytes"
    [low increased, low pairBytes, .result 46, .result 47]] ++ half 48 49 small

def fits (b : Nat) := [Event.call 52 "core::convert::TryFrom::try_from" [low increased],
  .call 53 "core::result::Result::<T, E>::is_ok" [.result 52], .branch (.result 53) b]

-- Promotion starts the member tree with the entire old leaf, before
-- the member insert. Neither limit changes which value is inserted.
def promote :=
  let same := pair (.result 126) (field 33 1)
  [size 102 29, deref 103 (member 1 4),
   .call 104 "tree_store::page_store::page_manager::PageAllocator::allocate"
      [allocator, .result 102, .result 103], tried 105 104, arm 105 0,
   .call 272 "tree_store::page_store::base::PageMut::<'_>::memory_mut" [payload 105],
   size 110 29, .call 111 "core::ops::IndexMut::index_mut"
     [.result 272, .op "core::ops::RangeTo" [.result 110]],
   .call 112 "core::slice::<impl [T]>::copy_from_slice" [.result 111, .result 29],
   .call 113 "tree_store::page_store::base::Page::get_page_number" [payload 105],
   drop 114 (payload 105), drop 115 (.result 23),
   .call 116 "tree_store::btree_base::BtreeHeader::new"
     [.result 113, .name "tree_store::btree_base::DEFERRED", .op "Cast(IntToInt)" [.result 36]]] ++
  subtree 117 (just (.result 116)) ++ put 122 121 "3" ++
  [.call 126 "core::option::Option::<T>::is_some" [payload 124],
   .branch (.op "Eq" [.field same 0, .field same 1]) 1, header 130 121, unwrap 132 130] ++
  publish 133 false 132 ++ inserted false (field 33 1)

def Promotion :=
  Runs insertInner [0,0,1,0,0,0,0,0,1,0,0] (room 0 ++ promote) ∧
  Runs insertInner [0,0,1,0,0,1,0,0,0,1,0,0] (room 1 ++ fits 0 ++ promote)

def beginLeaf := room 1 ++ fits 1 ++ [
  .call 55 "alloc::vec::from_elem" [zero, .result 48], derefMut 56 (.result 55),
  width 57, width 58, .call 59 "tree_store::btree_base::RawLeafBuilder::<'a>::new"
    [.result 56, low increased, .result 57, .result 58, low keyBytes], pairs 60 32,
  .call 61 "core::iter::IntoIterator::into_iter" [.op "core::ops::Range" [zero, .result 60]]]

def live := [1, 2, 3, 8, 44, 55, 59, 60, 104, 106, 120]

def AddTurn (atGap : Bool) :=
  let b := if atGap then 1 else 0
  Turn insertInner 63 [1,b] live ([next 63 120, arm 63 1,
    .branch (.op "Eq" [payload 63, .input 59]) b] ++
    (if atGap then newMember 67 (.input 106) "1" (.input 8) else []) ++ copySlot 72 63 55 106)

-- The exit uses the live locals at the loop head. Each turn preserves
-- these origins, so only the sequence of appends varies with the gap.
def AddExit (atEnd : Bool) :=
  let b := if atEnd then 1 else 0
  Runs insertInner [0,0,1,0,0,1,1,0,b,0,0] (beginLeaf ++ [
    .call 63 "core::iter::Iterator::next" [.result 61], arm 63 0, pairs 66 32,
    .branch (.op "Eq" [payload 33, .result 66]) b] ++
    (if atEnd then newMember 79 (.result 59) "2" (.result 2) else []) ++
    [drop 84 (.result 59), drop 85 (.result 23), deref 86 (.result 55)] ++
    publish 87 true 86 ++ inserted false (field 33 1))

def Build :=
  origins insertInner 0 63 [0,0,1,0,0,1,1] live = some [.input 1, .input 2, .input 3,
    .result 2, .result 23, .result 32, payload 33, field 33 1, .result 55, .result 59, .result 61] ∧
  (∀ b, AddTurn b) ∧ ∀ b, AddExit b

end Ordered.Multimap.Code
