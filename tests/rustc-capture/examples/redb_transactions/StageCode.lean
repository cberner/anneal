-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Protocol
import StageMir
import TxReadMir
import StartMir

namespace MVCC.StageCode
open Flow StageMir

def name (i : Nat) (v : Value) :=
  Event.call i "alloc::string::ToString::to_string" [v]

def find (i : Nat) (map key : Value) :=
  Event.call i "alloc::collections::BTreeMap::<K, V, A>::get" [map, key]

def insert (i : Nat) (map key value : Value) :=
  Event.call i "alloc::collections::BTreeMap::<K, V, A>::insert" [map, key, value]

def remove (i : Nat) (map key : Value) :=
  Event.call i "alloc::collections::BTreeMap::<K, V, A>::remove" [map, key]

def asTable :=
  [Event.call 0 "db::TableHandle::name" [.input 3],
   .call 1 lookup.path [.input 1, .result 0,
     .op "tree_store::table_tree_base::TableType::Normal" []], tried 2 1]

def vacant := [find 0 (member 1 0) (.input 2), arm 0 0,
  .call 4 getOrCreate.path [member 1 3, .input 2, .input 3], tried 5 4]

def Open :=
  trace openTable [] = some [locked 0 (member 1 5), unwrap 1 0,
    derefMut 2 (.result 1), .call 3 openName.path [.result 2, .input 1, .input 2],
    .drop (.result 1), .returned (.result 3)] ∧
  trace openName [0] = some (asTable ++ [arm 2 0,
    .call 16 "transactions::TableNamespace::set_dirty" [.input 1, .input 2],
    .call 8 "db::TableHandle::name" [.input 3],
    cloned 9 (member 1 2), cloned 10 (member 1 1),
    .call 11 "tree_store::table_tree::TableTreeMut::page_allocator" [member 1 3],
    cloned 12 (.result 11), .call 13 buildTable.path
      [.result 8, component 2 0, .result 9, .result 10, .result 12, .input 2],
    ok (.result 13)]) ∧
  trace openName [1] = some (asTable ++ [arm 2 1, errorExit 6 2, .returned (.result 6)]) ∧
  trace lookup [1] = some [find 0 (member 1 0) (.input 2), arm 0 1, name 2 (.input 2),
    err (.op "error::TableError::TableAlreadyOpen" [.result 2, payload 0])] ∧
  trace lookup [0, 1] = some (vacant ++ [arm 5 1, errorExit 9 5, .returned (.result 9)]) ∧
  trace lookup [0, 0] = some (vacant ++ [arm 5 0,
    .call 16 clear.path [member 1 3, .input 2], name 11 (.input 2),
    .call 12 "core::panic::Location::<'a>::caller" [],
    insert 13 (member 1 0) (.result 11) (.result 12), ok (payload 5)]) ∧
  trace clear [] = some [remove 0 (member 1 3) (.input 2), .returned unit]

def marker := Value.op "core::marker::PhantomData" []

-- A leaked table retains the writer through BtreeMut. A forgotten
-- range can independently retain it even after the table drops.
def Owners :=
  trace buildTable [] = some [name 0 (.input 1), .call 1 getGuard.path [.input 6],
    .call 2 construct.path [.input 2, .result 1, .input 5, .input 3, .input 4],
    .returned (.op "table::Table" [.result 0, .input 6, .result 2])] ∧
  trace construct [] = some [.call 0 "alloc::vec::Vec::<T>::new" [],
    .returned (.op "tree_store::btree::BtreeMut" [.input 3, .input 2, .input 1,
      .input 4, .result 0, .input 5, marker, marker])] ∧
  trace getGuard [] = some [cloned 0 (member 1 3), .returned (.result 0)] ∧
  trace StageMir.range [] = some [.call 0 "key_range::KeyRange::key_bounds" [.input 2],
    .call 1 ranged.path [.input 1, payload 0, field 0 1],
    .drop (.input 2), .returned (.result 1)] ∧
  trace ranged [] = some [
    .call 0 "tree_store::btree::BtreeMut::<K, V>::range_bounds" [member 1 2, .input 2, .input 3],
    .call 1 "core::result::Result::<T, E>::map"
      [.result 0, .op borrow.path [member 1 1]], .returned (.result 1)] ∧
  trace borrow [] = some [.call 0 getGuard.path [member 1 0],
    .call 1 TxReadMir.newRange.path [.input 2, .result 0], .returned (.result 1)] ∧
  trace tryWrite [0, 1] = some [deref 0 (member 1 0),
    .call 1 "tree_store::page_store::page_manager::TransactionalMemory::check_io_errors"
      [.result 0], tried 2 1, arm 2 0, cloned 30 (member 1 1),
    .call 8 StartMir.trySlot.path [.result 30],
    .call 9 "core::option::Option::<T>::ok_or"
      [.result 8, .op "error::TransactionError::WouldBlock" []],
    tried 10 9, arm 10 1, errorExit 13 10, .returned (.result 13)]

def closing := [locked 0 (member 1 5), unwrap 1 0,
  .call 2 "transactions::WriteTransaction::is_poisoned" [.input 1]]

def Close :=
  trace dropTable [] = some [deref 0 (member 1 0),
    .call 1 root.path [member 1 2],
    .call 2 "core::option::Option::<T>::map" [.result 1, .op length.path []],
    .call 3 "core::option::Option::<T>::unwrap_or_default" [.result 2],
    .call 4 close.path [member 1 1, .result 0, member 1 2, .result 3],
    .returned unit] ∧
  trace length [] = some [.returned (member 2 2)] ∧
  trace close [0] = some (closing ++ [.branch (.result 2) 0, derefMut 7 (.result 1),
    .call 8 closeName.path [.result 7, .input 2, .input 3, .input 4],
    .drop (.result 1), .returned unit]) ∧
  trace close [1] = some (closing ++ [.branch (.result 2) 1, derefMut 4 (.result 1),
    .call 5 "transactions::TableNamespace::close_table_without_update" [.result 4, .input 2],
    .drop (.result 1), .returned unit]) ∧
  trace closeName [] = some [remove 0 (member 1 0) (.input 2),
    .call 1 "core::option::Option::<T>::unwrap" [.result 0],
    .call 2 root.path [.input 3],
    .call 3 stage.path [member 1 3, .input 2, .result 2, .input 4], .returned unit] ∧
  trace root [] = some [.returned (member 1 2)] ∧
  trace stage [] = some [
    .call 0 "core::option::Option::<T>::as_ref" [.input 3],
    .call 1 "core::option::Option::<T>::is_some_and" [.result 0, .op dirty.path [member 1 2]],
    name 2 (.input 2),
    insert 3 (member 1 3) (.result 2) (.op "tuple" [.input 3, .input 4, .result 1]),
    .returned unit] ∧
  trace dirty [] = some [
    .call 0 "tree_store::page_store::page_manager::PageAllocator::uncommitted"
      [member 1 0, member 2 0], .returned (.result 0)]

def openDir := [Event.call 0 root.path [member 1 0], cloned 1 (member 1 1),
  .call 2 "tree_store::page_store::page_manager::PageAllocator::resolver" [member 1 2],
  .call 3 TxReadMir.tableTree.path [.result 0,
    .op "tree_store::page_store::base::PageHint::None" [], .result 1, .result 2],
  tried 4 3, arm 4 0, .call 22 "tree_store::table_tree::TableTree::get_table"
    [payload 4, .input 2, .input 3],
  .call 10 "core::result::Result::<T, E>::as_mut" [.result 22], arm 10 0]

def existing (hit : Nat) :=
  openDir ++ [.branch (.tag (payload 10)) 1, find 13 (member 1 3) (.input 2), arm 13 hit]

def readName (hit : Nat) := [Event.call 0 readStaged.path [.input 1, .input 2, .input 3],
  tried 1 0, arm 1 0, .branch (.tag (payload 1)) hit]

def result (v : Value) :=
  [Event.branch (.tag v) 0, .drop v, ok (pair (.field v 0) (.field v 1))]

def Reopen :=
  trace readStaged [0, 0, 1, 1] = some (existing 1 ++ [
    .call 15 setHeader.path [component 10 0, component 13 0, component 13 1],
    .drop (payload 4), .returned (.result 22)]) ∧
  trace readStaged [0, 0, 1, 0] = some (existing 0 ++ [
    .drop (payload 4), .returned (.result 22)]) ∧
  trace readStaged [0, 0, 0] = some (openDir ++ [
    .branch (.tag (payload 10)) 0, .drop (payload 4), .returned (.result 22)]) ∧
  trace setHeader [0] = some [.branch (.tag (.input 1)) 0,
    .store (member 1 0) (.input 2), .store (member 1 1) (.input 3), .returned unit] ∧
  trace getOrCreate [0, 1, 0] = some (readName 1 ++ result (component 1 0)) ∧
  trace getOrCreate [0, 0, 0, 0] = some (readName 0 ++ [
    .call 25 "tree_store::table_tree_base::InternalTableDefinition::new"
      [.input 3, nothing, .lit 0],
    .call 9 "tree_store::btree::BtreeMut::<K, V>::insert" [member 1 0, .input 2, .result 25],
    tried 10 9, arm 10 0, .drop (payload 10)] ++ result (.result 25))

def Law := Open ∧ Owners ∧ Close ∧ Reopen

end MVCC.StageCode
