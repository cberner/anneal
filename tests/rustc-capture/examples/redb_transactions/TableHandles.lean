-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HandleCode

namespace MVCC.Handles
open Flow TxReadMir

-- The untyped constructors give the guard to the table itself.
-- The typed constructor also gives a clone to the Btree. The roots
-- and all guard references come from the original directory lookup.
def rawOpen (b constructor : Body) (multiple : Bool) (guard : Nat) :=
  let counts := if multiple then [component 8 1] else []
  trace b [1] = some ((lookup b multiple true).take 3 ++
    [arm 2 1, errorExit 6 2, .drop (.input 2), .returned (.result 6)]) ∧
  trace b [0, 1] = some (lookup b multiple true ++
    [arm 8 1, errorExit 11 8, .drop (.input 2), .returned (.result 11)]) ∧
  trace b [0, 0, if multiple then 1 else 0] = some (found b multiple true ++ [
    directoryGuard guard, cloned 15 (.result guard), cloned 16 (member 1 0),
    resolver 17 16, .call 18 constructor.path
      ([.result 0, component 8 0] ++ counts ++
        [component 8 2, component 8 3, .result 15, .result 17]),
    .drop (payload 8), .drop (.input 2), ok (.result 18)])

def marker := Value.op "core::marker::PhantomData" []
def name := Event.call 0 "alloc::string::ToString::to_string" [.input 1]

def Raw :=
  rawOpen openRaw raw false 14 ∧ rawOpen openMultiRaw rawMulti true 13 ∧
  trace raw [] = some [name,
    .call 1 rawBtree.path [.input 2, .input 3, .input 4, .input 6, clean],
    .returned (.op "table::ReadOnlyUntypedTable" [.result 0, .result 1, .input 5])] ∧
  trace rawMulti [] = some [name,
    .call 1 "tree_store::multimap_btree::DynamicCollection::<V>::fixed_width_with"
      [.input 5], cloned 2 (.input 7),
    .call 3 rawBtree.path [.input 2, .input 4, .result 1, .result 2, clean],
    .returned (.op "multimap_table::ReadOnlyUntypedMultimapTable"
      [.result 0, .input 3, .result 3, clean, .input 4, .input 5, .input 7, .input 6])] ∧
  trace rawBtree [] = some [.returned (.op "tree_store::btree::RawBtree"
    [.input 4, .input 1, .input 5, .input 2, .input 3])]

def Multi :=
  trace openMulti [0, 1] = some (lookup openMulti true false ++
    [arm 8 1, errorExit 11 8, .returned (.result 11)]) ∧
  trace openMulti [0, 0, 1, 0] = some (found openMulti true false ++ [
    .call 13 "db::MultimapTableHandle::name" [.input 2],
    directoryGuard 15, cloned 16 (.result 15), cloned 17 (member 1 0),
    resolver 18 17, .call 19 multi.path
      [.result 13, component 8 0, component 8 1, clean, .result 16, .result 18],
    tried 20 19, arm 20 0, .drop (payload 8), ok (payload 20)]) ∧
  trace multi [0] = some [name, cloned 1 (.input 5), cloned 2 (.input 6),
    .call 3 btree.path [.input 2, .input 4, .result 1, .result 2],
    tried 4 3, arm 4 0, ok (.op "multimap_table::ReadOnlyMultimapTable"
      [.result 0, payload 4, .input 3, .input 6, .input 5, marker])]

def Clones :=
  trace cloneRange [] = some [cloned 0 (member 1 0), cloned 1 (member 1 1),
    cloned 2 (member 1 2), .returned (.op "table::Range"
      [.result 0, .result 1, .result 2])] ∧
  trace cloneOwned [] = some [cloned 0 (member 1 0), cloned 1 (member 1 1),
    .returned (.op "table::OwnedRange" [.result 0, .result 1])]

def absent := Value.op "core::prelude::v1::None" []

def subtree (i : Nat) (bounds root mem : Value) :=
  Event.call i "tree_store::btree_cursor_range::BtreeCursorRange::<K, V>::new"
    [bounds, root, mem, .op "tree_store::page_store::base::PageHint::None" []]

def findValues (b : Body) (fullRange : String) :=
  trace b [0, 1, 0] = some (get ++ [tried 2 1, arm 2 0,
    .branch (.tag (payload 2)) 1, cloned 9 (member 1 4), cloned 10 (member 1 3),
    .call 11 fromCollection.path [component 2 0, .result 9, .result 10],
    tried 12 11, arm 12 0, .drop (.input 2), ok (payload 12)]) ∧
  trace b [0, 0, 0] = some (get ++ [tried 2 1, arm 2 0,
    .branch (.tag (payload 2)) 0, cloned 31 (member 1 3),
    subtree 17 (.name fullRange)
      absent (.result 31),
    tried 18 17, arm 18 0, cloned 20 (member 1 4),
    .call 23 newSubtree.path [payload 18, .lit 0, .result 20], .drop (.input 2),
    ok (.result 23)])

def value (i : Nat) :=
  Event.call i "tree_store::btree_base::AccessGuard::<'a, V>::value" [.input 1]

def collection := [value 0,
  .call 1 "tree_store::multimap_btree::DynamicCollection::<V>::collection_type"
    [.result 0]]

def valueIter (variant count guard : Value) :=
  [Event.call 1 "tree_store::page_store::base::PageTracker::closed" [],
   .call 2 "alloc::sync::Arc::<T>::new" [.result 1],
   .call 3 "alloc::vec::Vec::<T>::new" [],
   .returned (.op "multimap_table::MultimapValue"
     [just variant, count, absent, .result 2, .result 3, guard, absent, marker])]

-- Inline, subtree and absent-key results all retain the same guard.
-- The write-side remove_all uses a separate free-on-drop protocol.
def Values :=
  findValues multiGet
    "<multimap_table::ReadOnlyMultimapTable<K, V> as multimap_table::ReadableMultimapTable<K, V>>::get::<'_, impl Borrow<K::SelfType<'a>>>::promoted[0]" ∧
  findValues multiInner
    "multimap_table::ReadOnlyMultimapTable::<K, V>::get_inner::<'_, impl Borrow<K::SelfType<'a>>>::promoted[0]" ∧
  trace fromCollection [0, 1, 0] = some (collection ++ [arm 1 0,
    .call 5 "types::Value::fixed_width" [], .call 6 "types::Value::fixed_width" [],
    .call 7 "multimap_table::LeafKeyIter::<'a, V>::new" [.input 1, .result 5, .result 6],
    .call 8 newInline.path [.result 7, .input 2],
    .branch (.lit 1) 1, .drop (.input 3), .branch (.lit 0) 0, ok (.result 8)]) ∧
  trace fromCollection [1, 0, 0, 1] = some (collection ++ [arm 1 1, value 4,
    .call 10 "tree_store::multimap_btree::DynamicCollection::<V>::as_subtree" [.result 4],
    subtree 11 (.name "multimap_table::MultimapValue::<'_, V>::from_collection::promoted[0]")
      (just (payload 10)) (.input 3),
    tried 12 11, arm 12 0, value 14,
    .call 17 "tree_store::multimap_btree::DynamicCollection::<V>::get_num_values" [.result 14],
    .call 18 newSubtree.path [payload 12, .result 17, .input 2],
    .branch (.lit 0) 0, .branch (.lit 1) 1, .drop (.input 1), ok (.result 18)]) ∧
  trace newInline [] = some
    (.call 0 "multimap_table::LeafKeyIter::<'a, V>::num_values" [.input 1] ::
      valueIter (.op "multimap_table::ValueIterState::InlineLeaf" [.input 1])
        (.result 0) (.input 2)) ∧
  trace newSubtree [] = some
    (.call 0 "alloc::boxed::Box::<T>::new" [.input 1] ::
      valueIter (.op "multimap_table::ValueIterState::Subtree" [.result 0])
        (.input 2) (.input 3)) ∧
  trace multiOwnedGet [0] = some [
    .call 0 multiInner.path [.input 1, .input 2], tried 1 0, arm 1 0,
    cloned 4 (member 1 4), .call 7 ownedSet.path [payload 1, .result 4], ok (.result 7)] ∧
  trace ownedSet [] = some [
    .returned (.op "multimap_table::OwnedMultimapValue" [.input 1, .input 2])]

def multiBounds :=
  [Event.call 0 "key_range::KeyRange::key_bounds" [.input 2],
   .call 1 multiBounded.path [.input 1, payload 0, .field (.result 0) 1]]

def Pairs :=
  trace multiRange [] = some (multiBounds ++ [.drop (.input 2), .returned (.result 1)]) ∧
  trace multiBounded [0] = some [
    .call 0 "tree_store::btree::Btree::<K, V>::range_bounds"
      [member 1 1, .input 2, .input 3], tried 1 0, arm 1 0,
    cloned 11 (member 1 4), cloned 7 (member 1 3),
    .call 8 multiIter.path [payload 1, .result 11, .result 7], ok (.result 8)] ∧
  trace multiIter [] = some [
    .call 0 "core::default::Default::default" [],
    .returned (.op "multimap_table::MultimapRange"
      [.input 1, .input 3, .input 2, marker, marker, .result 0])] ∧
  trace multiOwnedRange [0] = some (multiBounds ++ [
    tried 2 1, arm 2 0, cloned 5 (member 1 4),
    .call 8 ownedPairs.path [payload 2, .result 5], .drop (.input 2), ok (.result 8)]) ∧
  trace ownedPairs [] = some [
    .returned (.op "multimap_table::OwnedMultimapRange" [.input 1, .input 2])]

def pairStep (b closure : Body) (method : String) :=
  trace b [0, 0] = some [
    .call 0 method [member 1 0], tried 1 0, arm 1 0, .branch (.tag (payload 1)) 0,
    .call 8 "tree_store::btree_iters::EntryGuard::<K, V>::key_data" [component 1 0],
    .call 9 "tree_store::btree_base::AccessGuard::<'a, V>::with_owned_value" [.result 8],
    .call 10 "tree_store::btree_iters::EntryGuard::<K, V>::into_raw" [component 1 0],
    .call 11 "tree_store::btree_base::AccessGuard::<'a, V>::with_page"
      [payload 10, .field (.result 10) 2],
    cloned 12 (member 1 2), cloned 13 (member 1 1),
    .call 14 fromCollection.path [.result 11, .result 12, .result 13],
    .call 15 "core::result::Result::<T, E>::map" [.result 14, .op closure.path [.result 9]],
    .returned (just (.result 15))] ∧
  trace closure [] = some [.returned (pair (member 1 0) (.input 2))]

def item := [cloned 0 (member 1 0), access 1 (.input 2) (.result 0), .returned (.result 1)]
def group := [cloned 0 (member 1 0), access 1 (member 2 0) (.result 0),
  cloned 2 (member 1 0), .call 3 ownedSet.path [member 2 1, .result 2],
  .returned (pair (.result 1) (.result 3))]

def Directions :=
  let f := "core::iter::Iterator::next"
  let b := "core::iter::DoubleEndedIterator::next_back"
  pairStep multiNext multiNextResult f ∧ pairStep multiBack multiBackResult b ∧
  direction setNext setNextMap setNextBuild f item ∧
  direction setBack setBackMap setBackBuild b item ∧
  direction pairsNext pairsNextMap pairsNextBuild f group ∧
  direction pairsBack pairsBackMap pairsBackBuild b group

def Law := Core ∧ Raw ∧ Multi ∧ Clones ∧ Values ∧ Pairs ∧ Directions

end MVCC.Handles
