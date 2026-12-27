-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import QueueCode
import PathMir

namespace MVCC.RepairCode
open Flow CommitMir TableMir ReclaimCode

def name := Value.name "transactions::ALLOCATOR_STATE_TABLE_NAME"
def flags := [Event.branch (member 1 13) 1, deref 58 (member 1 1),
  .call 59 "tree_store::page_store::page_manager::TransactionalMemory::needs_repair"
    [.result 58]]

-- Both the mutable directory and the queue are projections of the same
-- locked namespace. Carry the queue through delete, both skip paths,
-- successful repair and publication to the residual drain.
def Getter :=
  trace systemQueue [] = some [cloned 0 (member 1 1), .returned (.result 0)] ∧
  slice durableCommit 138 140 [0, 0] = some [
    locked 138 (member 1 6), unwrap 42 138, deref 43 (.result 42),
    .call 44 systemQueue.path [.result 43], derefMut 45 (.result 42),
    CommitCode.flush 46 45, tried 47 46, arm 47 0,
    .call 139 "tree_store::table_tree::TableTreeMut::delete_table"
      [payload 47, name, .op "tree_store::table_tree_base::TableType::Normal" []],
    .call 52 "core::result::Result::<T, E>::map_err"
      [.result 139, .op "transactions::WriteTransaction::durable_commit::{closure#1}" []],
    tried 53 52, arm 53 0, .stopped 140] ∧
  origins durableCommit 138 140 [0, 0] [1, 89, 94] =
    some [.input 1, .result 44, payload 47] ∧
  slice durableCommit 140 69 [0] = some [.branch (member 1 13) 0, .stopped 69] ∧
  slice durableCommit 140 69 [1, 1] =
    some (flags ++ [.branch (.result 59) 1, .stopped 69]) ∧
  slice durableCommit 140 69 [1, 0, 0] = some (flags ++ [
    .branch (.result 59) 0, .call 62 PathMir.createFlush.path
      [.input 94, name, .op saveAllocator.path [.input 1, .input 89]],
    tried 63 62, arm 63 0, .stopped 69]) ∧
  events PathMir.createFlush [1, 0, 1, 0, 0, 0, 0] [25, 26] = some [
    .call 25 "core::ops::FnOnce::call_once" [.input 3, pair (.input 1) (.result 24)],
    tried 26 25, returnedUnit] ∧
  (∀ ds, ds = [0] ∨ ds = [1, 1] ∨ ds = [1, 0, 0] →
    origins durableCommit 140 69 ds [1, 89, 94] =
      some [.input 1, .input 89, .input 94]) ∧
  origins durableCommit 69 93 [0, 0] [89, 147, 188] =
    some [.input 89, .result 142, .result 91] ∧
  sectionEvents durableCommit 69 93 [0, 0] [76, 85, 86, 87, 88, 89, 90, 91] =
    some [CommitCode.durableCall, .call 85 PublishMir.clear.path [.result 83, .result 84],
      deref 86 (.input 89), locked 87 (.result 86), unwrap 88 87,
      derefMut 89 (.result 88), QueueCode.drain 90 (.result 89) QueueCode.all,
      iterator 91 (.result 90), .stopped 93]

def writer := member 1 0
def epoch := Value.field writer 4

def reserve := [deref 1 (.field writer 1),
  .call 2 "tree_store::page_store::page_manager::TransactionalMemory::reserve_allocator_state"
    [.result 1, .input 3, epoch], tried 3 2]

def store := reserve ++ [arm 3 0, cloned 40 (member 1 1),
  .call 9 storeSystem.path [writer, .input 2, epoch, .result 40, nothing], tried 10 9]

def attempt := store ++ [arm 10 0, deref 41 (.field writer 1),
  .call 15 "tree_store::page_store::page_manager::TransactionalMemory::try_save_allocator_state"
    [.result 41, .input 3, payload 3], tried 16 15]

def peek := [Event.call 21 "tree_store::btree::BtreeMut::<K, V>::last" [.input 3],
  tried 22 21]

def remove := peek ++ [arm 22 0, .branch (.tag (payload 22)) 1,
  value 28 (.field (component 22 0) 0),
  drop 29 (component 22 0),
  .call 30 "tree_store::btree::BtreeMut::<K, V>::remove" [.input 3, .result 28],
  tried 31 30]

def args : List Value := [.input 1, .input 2, .input 3]

-- Failure of a service exits with its residual. A successful false
-- answer alone runs the inner removal loop and retries the snapshot.
def Errors :=
  trace saveAllocator [1] =
    some (reserve ++ [arm 3 1, errorExit 7 3, .returned (.result 7)]) ∧
  trace saveAllocator [0, 1] =
    some (store ++ [arm 10 1, errorExit 13 10, .returned (.result 13)]) ∧
  trace saveAllocator [0, 0, 1] =
    some (attempt ++ [arm 16 1, errorExit 19 16, .returned (.result 19)]) ∧
  resume saveAllocator none (.next 21 .input [1] id) =
    some (peek ++ [arm 22 1, errorExit 25 22, .returned (.result 25)]) ∧
  resume saveAllocator none (.next 21 .input [0, 1, 1] id) =
    some (remove ++ [arm 31 1, errorExit 34 31, .returned (.result 34)])

def Reset : Nat → Prop
  | 0 =>
    slice saveAllocator 21 1 [0, 0] =
      some (peek ++ [arm 22 0, .branch (.tag (payload 22)) 0, .stopped 1]) ∧
    origins saveAllocator 21 1 [0, 0] [1, 2, 3] = some args
  | n + 1 =>
    turn saveAllocator 21 [0, 1, 0] =
      some (remove ++ [arm 31 0, .drop (payload 31), .stopped 21]) ∧
    turnOrigins saveAllocator 21 [0, 1, 0] [1, 2, 3] = some args ∧ Reset n

-- One retry descriptor per failed snapshot. Its pages are in the
-- order written by store_system_freed_pages, and the count is the
-- number of successful last/remove pairs before the next reservation.
structure Retry where
  pages : List Nat
  removed : Nat

def Written (pages : List Nat) :=
  if pages.isEmpty then
    events storeSystem [1, 1] [13] = some [ok (.lit 0)]
  else QueueCode.record pages = some (QueueCode.opened ++ [ok (.lit 1)])

def Attempts (last : List Nat) : List Retry → Prop
  | [] => Written last ∧ resume saveAllocator none (.next 1 .input [0, 0, 0, 1] id) =
      some (attempt ++ [arm 16 0, .branch (payload 16) 1, returnedUnit])
  | r :: rs => Written r.pages ∧
    slice saveAllocator 1 21 [0, 0, 0, 0] =
      some (attempt ++ [arm 16 0, .branch (payload 16) 0, .stopped 21]) ∧
    origins saveAllocator 1 21 [0, 0, 0, 0] [1, 2, 3] = some args ∧
    Reset r.removed ∧ Attempts last rs

def Law :=
  Getter ∧ Errors ∧ slice saveAllocator 0 1 [] = some [.stopped 1] ∧
  origins saveAllocator 0 1 [] [1, 2, 3] = some args ∧
  ∀ last rs, Attempts last rs

end MVCC.RepairCode
