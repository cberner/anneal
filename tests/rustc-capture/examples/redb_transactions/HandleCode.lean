-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TxReadMir

namespace MVCC.Handles
open Flow TxReadMir

def clean : Value := .op "tree_store::page_store::base::PageHint::Clean" []

def resolver (i k : Nat) : Event :=
  .call i "tree_store::page_store::page_manager::PageResolver::new" [.result k]

def openRoot : List Event :=
  [.call 0 "alloc::sync::Arc::<T>::new" [.input 2], cloned 1 (.input 1),
   resolver 2 1, .call 3 "tree_store::table_tree::TableTree::new"
     [.input 3, clean, .result 0, .result 2],
   .call 4 "core::result::Result::<T, E>::map_err"
     [.result 3, .name "error::TransactionError::Storage"], tried 5 4]

def tree (args : List Value) : Event :=
  .call 1 "tree_store::btree::Btree::<K, V>::new" args

def openDirectory : List Event :=
  [cloned 0 (.input 4), tree [.input 1, .input 2, .input 3, .result 0],
   tried 2 1]

def loadPage : List Event :=
  [.branch (.tag (.input 1)) 1,
   .call 1 "tree_store::page_store::page_manager::PageResolver::get_page"
     [.input 4, .field (member 1 0) 0, .input 2], tried 2 1]

def madeTree (cached : Value) : Event :=
  let marker := Value.op "core::marker::PhantomData" []
  ok (.op "tree_store::btree::Btree"
       [.input 4, .input 3, cached, .input 1, .input 2, marker, marker])

-- On the nonempty path a failed page fetch drops the resolver and
-- the Arc containing the registration. No ReadTransaction is returned.
def Open :=
  trace transaction [0] = some (openRoot ++
    [arm 5 0, ok (.op "transactions::ReadTransaction" [.input 1, payload 5])]) ∧
  trace transaction [1] = some (openRoot ++
    [arm 5 1, errorExit 9 5, .drop (.input 1), .returned (.result 9)]) ∧
  trace tableTree [0] = some (openDirectory ++ [arm 2 0,
    ok (.op "tree_store::table_tree::TableTree" [payload 2, .input 4])]) ∧
  trace tableTree [1] = some (openDirectory ++
    [arm 2 1, errorExit 6 2, .drop (.input 4), .returned (.result 6)]) ∧
  trace btree [0] = some
    [.branch (.tag (.input 1)) 0, madeTree (.op "core::prelude::v1::None" [])] ∧
  trace btree [1, 0] = some (loadPage ++
    [arm 2 0, madeTree (just (payload 2))]) ∧
  trace btree [1, 1] = some (loadPage ++
    [arm 2 1, errorExit 6 2, .drop (.input 4), .drop (.input 3),
     .returned (.result 6)])

def directoryGuard (i : Nat) : Event :=
  .call i "tree_store::table_tree::TableTree::transaction_guard" [member 1 1]

def strong : List Event :=
  [directoryGuard 0, .call 1 "alloc::sync::Arc::<T, A>::strong_count" [.result 0]]

def Close :=
  trace treeGuard [] = some
    [.call 0 "tree_store::btree::Btree::<K, V>::transaction_guard" [member 1 0],
     .returned (.result 0)] ∧
  trace btreeGuard [] = some [.returned (member 1 1)] ∧
  trace close [0] = some (strong ++
    [.branch (.op "Gt" [.result 1, .lit 1]) 0, .drop (.input 1),
     ok (.op "tuple" [])]) ∧
  trace close [1] = some (strong ++
    [.branch (.op "Gt" [.result 1, .lit 1]) 1,
     .call 3 "alloc::boxed::Box::<T>::new" [.input 1],
     err (.op "error::TransactionError::ReadTransactionStillInUse" [.result 3])])

-- All four typed and untyped opens fail without creating a guard
-- when ok_or_else receives a missing definition.
def lookup (b : Body) (multi raw : Bool) :=
  let method := if multi then "db::MultimapTableHandle::name" else "db::TableHandle::name"
  let table := if multi then "tree_store::table_tree_base::TableType::Multimap"
               else "tree_store::table_tree_base::TableType::Normal"
  let resolve := if raw then "tree_store::table_tree::TableTree::get_table_untyped"
                 else "tree_store::table_tree::TableTree::get_table"
  [Event.call 0 method [.input 2], .call 1 resolve [member 1 1, .result 0, .op table []],
   tried 2 1, arm 2 0,
   .call 5 "core::option::Option::<T>::ok_or_else"
     [payload 2, .op (b.path ++ "::{closure#0}") [if raw then .result 0 else .input 2]],
   tried 8 5]

def found (b : Body) (multi raw : Bool) :=
  lookup b multi raw ++ [arm 8 0, .branch (.tag (payload 8)) (if multi then 1 else 0)]

-- Both get_table and transaction_guard use field 1 of the *same*
-- ReadTransaction. The table constructor gets the returned table root,
-- another reference to the same guard, and the original memory service.
def Table :=
  trace openTable [0, 1] = some (lookup openTable false false ++
    [arm 8 1, errorExit 11 8, .returned (.result 11)]) ∧
  trace openTable [0, 0, 0, 0] = some (found openTable false false ++ [
     .call 14 "db::TableHandle::name" [.input 2],
     .call 15 "alloc::string::ToString::to_string" [.result 14],
     directoryGuard 16, cloned 17 (.result 16), cloned 18 (member 1 0),
     resolver 19 18, .call 20 "table::ReadOnlyTable::<K, V>::new"
       [.result 15, component 8 0, clean, .result 17, .result 19],
     tried 21 20, arm 21 0, .drop (payload 8), ok (payload 21)]) ∧
  trace readTable [0] = some [cloned 0 (.input 4),
    tree [.input 2, .input 3, .result 0, .input 5], tried 2 1, arm 2 0,
    ok (.op "table::ReadOnlyTable" [.input 1, payload 2, .input 4])]

def get : List Event :=
  [.call 0 "core::borrow::Borrow::borrow" [.input 2],
   .call 1 "tree_store::btree::Btree::<K, V>::get" [member 1 1, .result 0]]

def cloneCaptured : Event := cloned 0 (.field (member 1 0) 2)

def access (i : Nat) (x guard : Value) : Event :=
  .call i "table::OwnedAccessGuard::<V>::new" [x, guard]

def Point :=
  trace point [] = some (get ++ [.drop (.input 2), .returned (.result 1)]) ∧
  trace ownedGet [0] = some (get ++
    [tried 2 1, arm 2 0, .call 5 "core::option::Option::<T>::map"
       [payload 2, .op "table::ReadOnlyTable::<K, V>::get_owned::{closure#0}"
          [.input 1]],
     .drop (.input 2), ok (.result 5)]) ∧
  trace ownResult [] =
    some [cloneCaptured, access 1 (.input 2) (.result 0), .returned (.result 1)] ∧
  trace ownedValue [] =
    some [.returned (.op "table::OwnedAccessGuard" [.input 1, .input 2])]

def bounds : List Event :=
  [.call 0 "key_range::KeyRange::key_bounds" [.input 2],
   .call 1 "table::ReadOnlyTable::<K, V>::range_in_bounds"
     [.input 1, payload 0, .field (.result 0) 1]]

def wrapped (name : String) : List Event :=
  [.call 0 "core::default::Default::default" [],
   .returned (.op name [.input 1, .input 2, .result 0])]

def Range :=
  trace borrowRange [] = some (bounds ++
    [.drop (.input 2), .returned (.result 1)]) ∧
  trace rangeIn [] = some
    [.call 0 "tree_store::btree::Btree::<K, V>::range_bounds"
       [member 1 1, .input 2, .input 3],
     .call 1 "core::result::Result::<T, E>::map" [.result 0,
       .op "table::ReadOnlyTable::<K, V>::range_in_bounds::{closure#0}"
         [.input 1]], .returned (.result 1)] ∧
  trace wrapRange [] = some [cloneCaptured,
    .call 1 "table::Range::<'_, K, V>::new" [.input 2, .result 0],
    .returned (.result 1)] ∧
  trace newRange [] = some (wrapped "table::Range") ∧
  trace ownedRange [0] = some (bounds ++
    [tried 2 1, arm 2 0, cloned 5 (member 1 2),
     .call 8 "table::OwnedRange::<K, V>::new" [payload 2, .result 5],
     .drop (.input 2), ok (.result 8)]) ∧
  trace wrapOwned [] =
    some [.returned (.op "table::OwnedRange" [.input 1, .input 2])]

def yields : List Event :=
  [cloned 0 (member 1 0), access 1 (member 2 0) (.result 0),
   cloned 2 (member 1 0), access 3 (member 2 1) (.result 2),
   .returned (pair (.result 1) (.result 3))]

def direction (iterator mapResult build : Body) (method : String)
    (result : List Event) :=
  trace iterator [] = some
    [.call 0 method [member 1 0],
     .call 1 "core::option::Option::<T>::map"
       [.result 0, .op mapResult.path [member 1 1]], .returned (.result 1)] ∧
  trace mapResult [] = some
    [.call 0 "core::result::Result::<T, E>::map"
       [.input 2, .op build.path [member 1 0]], .returned (.result 0)] ∧
  trace build [] = some result

def seek (b : Body) (closure method : String) :=
  trace b [0] = some
    [.call 0 "table::bound_to_bytes" [.input 2],
     .call 1 "tree_store::btree::Btree::<K, V>::cursor" [member 1 1],
     .call 2 "core::ops::Bound::<T>::as_ref" [.result 0],
     .call 3 "core::ops::Bound::<T>::map" [.result 2, .op closure []],
     .call 4 method [.result 1, .result 3], tried 5 4, arm 5 0,
     cloned 17 (member 1 2), .call 11 "table::Cursor::<'_, K, V>::new"
       [.result 1, .result 17], .drop (.result 0), .drop (.input 2),
     ok (.result 11)]

def Core :=
  Open ∧ Close ∧ Table ∧ Point ∧ Range ∧
  direction ownedNext ownedMapNext yieldNext "core::iter::Iterator::next" yields ∧
  direction ownedBack ownedMapBack yieldBack
    "core::iter::DoubleEndedIterator::next_back" yields ∧
  seek lower
    "<table::ReadOnlyTable<K, V> as table::ReadableTable<K, V>>::lower_bound::{closure#0}"
    "tree_store::btree_cursor::BtreeCursor::<K, V>::seek_lower_bound" ∧
  seek upper
    "<table::ReadOnlyTable<K, V> as table::ReadableTable<K, V>>::upper_bound::{closure#0}"
    "tree_store::btree_cursor::BtreeCursor::<K, V>::seek_upper_bound" ∧
  trace cursor [] = some (wrapped "table::Cursor")

end MVCC.Handles
