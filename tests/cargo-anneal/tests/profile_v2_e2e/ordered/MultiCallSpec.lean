-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiMir

namespace Ordered.Multimap.Code
open MultiFlow MultiMir

-- Symbolic operands name the argument or the call block that produced
-- them. Check every call, test, store and return on a successful path.
-- Implicit drops have the frame contract; explicit drop calls remain.
def observe (log : Option (List Event)) := log.map (List.filter fun e => match e with
  | .drop _ => false
  | _ => true)

def Runs (body : Body) (ds : List Nat) (events : List Event) :=
  observe (trace body ds) = some events

def outer := member 1 5
def count := member 1 1
def allocator := member 1 6
def field (i j : Nat) := Value.field (.result i) j
def borrow (i j : Nat) := Event.call i "core::borrow::Borrow::borrow" [.input j]
def guard (i : Nat) := Event.call i "transactions::WriteTransaction::transaction_guard" [member 1 2]
def resolver (i : Nat) (x : Value) := Event.call i
  "tree_store::page_store::page_manager::PageAllocator::resolver" [x]
def width (i : Nat) := Event.call i "types::Value::fixed_width" []
def val (i : Nat) (x : Value) := Event.call i "tree_store::btree_base::AccessGuard::<'a, V>::value" [x]
def kind (i j : Nat) := Event.call i
  "tree_store::multimap_btree::DynamicCollection::<V>::collection_type" [.result j]
def root (i j : Nat) := Event.call i
  "tree_store::multimap_btree::DynamicCollection::<V>::as_subtree" [.result j]
def hint := Value.op "tree_store::page_store::base::PageHint::None" []
def absent := Value.op "core::prelude::v1::None" []
def marker := Value.op "core::marker::PhantomData" []
def cursor (i : Nat) (full : String) (start mem : Value) := Event.call i
  "tree_store::btree_cursor_range::BtreeCursorRange::<K, V>::new" [.name full, start, mem, hint]

def Counts :=
  Runs readLen [] [ok (member 1 2)] ∧ Runs writeLen [] [ok count] ∧
  Runs empty [0] [.call 0 "table::ReadableTableMetadata::len" [.input 1],
    tried 1 0, arm 1 0, ok (.op "Eq" [payload 1, .lit 0])]

def openBounds (callee : Body) :=
  [Event.call 0 "key_range::KeyRange::key_bounds" [.input 2],
   .call 1 callee.path [.input 1, payload 0, field 0 1]]

def make := Event.call 8 makeRange.path [payload 1, .result 11, .result 7]

def Ranges :=
  Runs iter [] [.call 0 "multimap_table::ReadableMultimapTable::range"
    [.input 1, .op "core::ops::RangeFull" []], .returned (.result 0)] ∧
  Runs writeRange [] (openBounds writeBounds ++ [.returned (.result 1)]) ∧
  Runs readRange [] (openBounds readBounds ++ [.returned (.result 1)]) ∧
  Runs rangeOwned [0] (openBounds readBounds ++ [tried 2 1, arm 2 0,
    cloned 5 (member 1 4), .call 8 ownedRange.path [payload 2, .result 5], ok (.result 8)]) ∧
  Runs readBounds [0] [.call 0 "tree_store::btree::Btree::<K, V>::range_bounds"
    [member 1 1, .input 2, .input 3], tried 1 0, arm 1 0, cloned 11 (member 1 4),
    cloned 7 (member 1 3), make, ok (.result 8)] ∧
  Runs writeBounds [0] [.call 0 "tree_store::btree::BtreeMut::<K, V>::range_bounds"
    [outer, .input 2, .input 3], tried 1 0, arm 1 0, guard 11, resolver 7 allocator,
    make, ok (.result 8)] ∧
  Runs makeRange [] [.call 0 "core::default::Default::default" [],
    .returned (.op "multimap_table::MultimapRange"
      [.input 1, .input 3, .input 2, marker, marker, .result 0])] ∧
  Runs ownedRange [] [.returned (.op "multimap_table::OwnedMultimapRange" [.input 1, .input 2])]

def found (b : Nat) := [borrow 0 2,
  .call 1 "tree_store::btree::Btree::<K, V>::get" [member 1 1, .result 0],
  tried 2 1, arm 2 0, .branch (.tag (payload 2)) b]

def mutableGet (b : Nat) := [guard 0, borrow 1 2,
  .call 2 "tree_store::btree::BtreeMut::<K, V>::get" [outer, .result 1],
  tried 3 2, arm 3 0, .branch (.tag (payload 3)) b]

def collection (i tx mem : Nat) := [Event.call 11
  "multimap_table::MultimapValue::<'a, V>::from_collection"
  [component i 0, .result tx, .result mem], tried 12 11, arm 12 0, ok (payload 12)]

def missing (i j tx : Nat) := Event.call i "multimap_table::MultimapValue::<'a, V>::new_subtree"
  [payload j, .lit 0, .result tx]

def Fetch (b : Body) (full : String) :=
  Runs b [0, 1, 0] (found 1 ++ [cloned 9 (member 1 4), cloned 10 (member 1 3)] ++
    collection 2 9 10) ∧
  Runs b [0, 0, 0] (found 0 ++ [cloned 31 (member 1 3), cursor 17 full absent (.result 31),
    tried 18 17, arm 18 0, cloned 20 (member 1 4), missing 23 18 20, ok (.result 23)])

def Gets :=
  Fetch readGet
    "<multimap_table::ReadOnlyMultimapTable<K, V> as multimap_table::ReadableMultimapTable<K, V>>::get::<'_, impl Borrow<K::SelfType<'a>>>::promoted[0]" ∧
  Fetch getInner
    "multimap_table::ReadOnlyMultimapTable::<K, V>::get_inner::<'_, impl Borrow<K::SelfType<'a>>>::promoted[0]" ∧
  Runs getOwned [0] [.call 0 getInner.path [.input 1, .input 2], tried 1 0, arm 1 0,
    cloned 4 (member 1 4), .call 7 ownedValue.path
      [payload 1, .result 4], ok (.result 7)] ∧
  Runs ownedValue [] [.returned (.op "multimap_table::OwnedMultimapValue" [.input 1, .input 2])] ∧
  Runs writeGet [0, 1, 0] (mutableGet 1 ++ [resolver 10 allocator] ++ collection 3 0 10) ∧
  Runs writeGet [0, 0, 0] (mutableGet 0 ++ [resolver 31 allocator,
    cursor 17 "<multimap_table::MultimapTable<'_, K, V> as multimap_table::ReadableMultimapTable<K, V>>::get::<'_, impl Borrow<K::SelfType<'a>>>::promoted[0]"
      absent (.result 31), tried 18 17, arm 18 0, missing 20 18 0, ok (.result 20)])

def Wrapper (b inner : Body) := Runs b [] [
  .call 0 "table::PanicGuard::<'txn>::new" [member 1 2],
  .call 1 inner.path [.input 1, .input 2, .input 3],
  .call 2 "table::PanicGuard::<'txn>::disarm" [.result 0], .returned (.result 1)]

def checked (op : String) (x y : Value) := Value.op op [x, y]
def add (x y : Value) := checked "AddWithOverflow" x y
def sub (x y : Value) := checked "SubWithOverflow" x y
def safe (v : Value) := Event.check (.field v 1) false
def low (v : Value) := Value.field v 0
def change (v : Value) := [safe v, .store count (low v)]
def one := Value.lit 1
def zero := Value.lit 0
def size (i j : Nat) := Event.call i "core::slice::<impl [T]>::len" [.result j]
def encode (i : Nat) (arg : Value) := Event.call i "types::Value::as_bytes" [arg]
def asRef (i j : Nat) := Event.call i "core::convert::AsRef::as_ref" [.result j]
def unwrap (i j : Nat) := Event.call i "core::option::Option::<T>::unwrap" [.result j]
def drop (i : Nat) (x : Value) := Event.call i "core::mem::drop" [x]
def leaf (i j k l : Nat) := Event.call i "tree_store::btree_base::LeafAccessor::<'a>::new"
  [.result j, .result k, .result l]
def pairs (i j : Nat) := Event.call i "tree_store::btree_base::LeafAccessor::<'a>::num_pairs" [.result j]
def half (i j b : Nat) := [Event.call j
  "tree_store::page_store::page_manager::PageAllocator::get_page_size" [allocator],
  .check (.op "Eq" [.lit 2, zero]) false,
  .branch (.op "Lt" [.result i, .op "Div" [.result j, .lit 2]]) b]

def subtree (i : Nat) (h : Value) := [guard i, cloned (i+1) allocator,
  cloned (i+2) (member 1 3), cloned (i+3) (member 1 4),
  .call (i+4) "tree_store::btree::BtreeMut::<K, V>::new"
    [h, .result i, .result (i+1), .result (i+2), .result (i+3)]]

def publish (i : Nat) (inline : Bool) (src : Nat) :=
  let pack := if inline then "tree_store::multimap_btree::DynamicCollection::<V>::make_inline_data"
    else "tree_store::multimap_btree::DynamicCollection::<V>::make_subtree_data"
  [Event.call i pack [.result src], borrow (i+1) 2, deref (i+2) (.result i),
   .call (i+3) "tree_store::multimap_btree::DynamicCollection::<V>::new" [.result (i+2)],
   .call (i+4) "tree_store::btree::BtreeMut::<K, V>::insert"
     [outer, .result (i+1), .result (i+3)], tried (i+5) (i+4), arm (i+5) 0]

-- A turn returns to the loop head with the same projected handles. The
-- next index and builder contents are state of the services behind them.
def Turn (b : Body) (pc : Nat) (ds live : List Nat) (es : List Event) :=
  observe (turn b pc ds) = some (es ++ [.stopped pc]) ∧
  turnOrigins b pc ds live = some (live.map Value.input)

def next (i j : Nat) := Event.call i "core::iter::Iterator::next" [.input j]
def append (i : Nat) (builder key value : Value) := Event.call i
  "tree_store::btree_base::RawLeafBuilder::<'a>::append" [builder, key, value]

def copySlot (i j a b : Nat) := [Event.call i "tree_store::btree_base::LeafAccessor::<'a>::entry"
  [.input a, payload j], unwrap (i+1) i,
  .call (i+2) "tree_store::btree_base::EntryAccessor::<'a>::key" [.result (i+1)],
  .call (i+3) "tree_store::btree_base::EntryAccessor::<'a>::value" [.result (i+1)],
  append (i+4) (.input b) (.result (i+2)) (.result (i+3))]

end Ordered.Multimap.Code
