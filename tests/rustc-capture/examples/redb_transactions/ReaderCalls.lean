-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import NativeLinks
import Readers

namespace MirView

-- A direct call must enter this item with its actual generic arguments
-- and arity. The path checks in Flow separately pin every actual operand.
def target (b : Body) (pc : Nat) : Option (Function × Nat) :=
  match fetch b pc with
  | some ⟨_, .call f args _ (some _)⟩ => some (f, args.length)
  | _ => none

def Calls (b : Body) (pc : Nat) (callee : Body) :=
  target b pc = some (callee.func, callee.arity)

end MirView

namespace MVCC.ReaderCalls

open Flow
open MirView (Calls)
open MirEvidenceTxReadMir

def Acquiring :=
  Calls body_beginRead 1 body_allocateRead ∧
  Calls body_beginRead 11 body_getMemory ∧
  Calls body_beginRead 8 body_transaction ∧
  Calls body_allocateRead 2 body_registerRead ∧
  Calls body_allocateRead 11 body_newRead ∧
  Calls body_transaction 3 body_tableTree ∧
  Calls body_tableTree 1 body_btree ∧
  Calls body_registerRead 0 body_sharedHeader ∧
  Calls body_sharedHeader 1 body_headerLock ∧
  Calls body_headerLock 2 body_multiple ∧
  Calls body_registerRead 31 body_snapshot ∧
  Calls body_snapshot 0 body_external ∧
  Calls body_snapshot 12 body_latestSlot ∧
  Calls body_latestSlot 1 body_secondarySlot ∧
  Calls body_latestSlot 3 body_primarySlot ∧
  Calls body_registerRead 18 body_addRef ∧
  Calls body_addRef 3 body_activeCount ∧
  Calls body_addRef 5 body_lockActive ∧
  Calls body_lockActive 0 body_multiple ∧
  Calls body_addRef 7 body_decrement

def Releasing :=
  Calls body_guardDrop 7 body_deallocate ∧
  Calls body_deallocate 3 body_removeRef ∧
  Calls body_removeRef 0 body_decrement ∧
  Calls body_removeRef 1 body_activeCount ∧
  Calls body_removeRef 3 body_releaseActive ∧
  Calls body_releaseActive 0 body_unlockActive ∧
  Calls body_unlockActive 0 body_multiple

def noRangeLock : List Event :=
  [.call 0 "db::ConcurrencyMode::is_multi_process_writable" [member 1 4],
    .branch (.result 0) 0, ok (.op "tuple" [])]

-- Both the mode in the shared-header call and the mode in the read of
-- externally_writable come from field 4 of the same memory. The mutex
-- guard survives the move into HeaderGuard. The None storage field
-- selects the branch without an external unlock.
def Local :=
  TxReadMir.multipleTags =
    [("db::ConcurrencyMode::ExclusiveWriter", 0),
     ("db::ConcurrencyMode::SingleWriter", 1),
     ("db::ConcurrencyMode::MultiWriter", 2)] ∧
  MirView.trace body_multiple [0] =
    some [.branch (.tag (.input 1)) 0, .returned (.op "Not" [.lit 1])] ∧
  MirView.trace body_external [0] =
    some [.branch (.tag (member 1 4)) 0, .returned (.lit 0)] ∧
  MirView.trace body_sharedHeader [] = some [deref 0 (member 1 1),
    .call 1 "tree_store::page_store::page_manager::TransactionalMemory::lock_header"
      [.result 0, member 1 6, member 1 4, .lit 0],
    .returned (.result 1)] ∧
  MirView.trace body_headerLock [0, 0] = some [locked 0 (.input 2),
    .call 1 "core::result::Result::<T, E>::unwrap" [.result 0],
    .call 2 "db::ConcurrencyMode::is_multi_process_writable" [.input 3],
    .branch (.result 2) 0, .branch (.lit 0) 0,
    ok (.op "tree_store::page_store::page_manager::HeaderGuard"
      [.op "core::prelude::v1::None" [], .result 1])] ∧
  MirView.trace body_headerDrop [0] =
    some [.branch (.tag (member 1 0)) 0, .returned unit] ∧
  MirView.trace body_lockActive [0] = some noRangeLock ∧
  MirView.trace body_unlockActive [0] = some noRangeLock ∧
  MirView.trace body_releaseActive [0] =
    some [.call 0 "tree_store::page_store::page_manager::TransactionalMemory::unlock_mp_transaction"
      [.input 1, .input 2], arm 0 0, .returned unit]

-- The two flags are different. The public in-process reader selects on
-- pending. The selector of an on-disk published slot uses unflushed.
def Index :=
  MirView.trace body_latestSlot [0] =
    some [.branch (member 1 2) 0,
      .call 3 TxReadMir.primarySlot.path [member 1 0], .returned (.result 3)] ∧
  MirView.trace body_latestSlot [1] =
    some [.branch (member 1 2) 1,
      .call 1 TxReadMir.secondarySlot.path [member 1 0], .returned (.result 1)] ∧
  MirView.trace body_publishedSlot [0] =
    some [.branch (member 1 3) 0,
      .call 3 TxReadMir.primarySlot.path [.input 1], .returned (.result 3)] ∧
  MirView.trace body_publishedSlot [1] =
    some [.branch (member 1 3) 1,
      .call 1 TxReadMir.secondarySlot.path [.input 1], .returned (.result 1)] ∧
  let a := member 1 0
  let b := Value.op "BitXor" [a, .lit 1]
  MirView.trace body_primarySlot [] = some [
    .check (.op "Lt" [a, .name "2_usize"]) true,
    .returned (.index (member 1 9) a)] ∧
  MirView.trace body_secondarySlot [] = some [
    .check (.op "Lt" [b, .name "2_usize"]) true,
    .returned (.index (member 1 9) b)]

variable {M : Type}

-- Read a single pair, keeping the origin of both projections. Mixing
-- fields from two distinct calls cannot return a pair here.
def pairAt (h : Header M) : Option (Snapshot M) :=
  match (MirView.trace body_snapshot [0, 0]).bind List.getLast? with
  | some (.returned (.op "core::prelude::v1::Ok" [.op "tuple"
      [.field (.result 12) 3, .field (.result 12) 1]])) =>
    (load h).map Version.user
  | _ => none

inductive Phase (M : Type) where
  | start
  | header
  | tracker
  | fetched (s : Snapshot M)
  | pinned (s : Snapshot M)
  | unlockHeader (s : Snapshot M)
  | released (s : Snapshot M)
  | complete (s : Snapshot M)

-- Interpret calls by the checked sites in Acquiring. In particular 18
-- must consume the id from the Try::branch of 31, under both guards.
def register (selection : Option (Snapshot M)) : MirView.Service (Phase M)
  | .start, .call 0 _ [.input 2] => some .header
  | .header, .call 30 _ [.field (.input 1) 0] => some .tracker
  | .tracker, .call 31 _ [.input 2, .field (.result 1) 0] =>
    selection.map Phase.fetched
  | .fetched s, .call 18 _ [.result 32, .input 2,
      .field (.field (.result 13) 0) 0, .field (.result 1) 0] =>
    some (.pinned s)
  | .pinned s, .drop (.field (.result 8) 0) => some (.unlockHeader s)
  | .unlockHeader s, .drop (.field (.result 1) 0) => some (.released s)
  | .released s, .returned (.op "core::prelude::v1::Ok" [.op "tuple"
      [.field (.field (.result 13) 0) 0, .field (.field (.result 13) 0) 1]]) =>
    some (.complete s)
  | x, .branch _ 0 => some x
  | x, .call 1 _ _ | x, .call 7 _ _ | x, .call 8 _ _
  | x, .call 13 _ _ | x, .call 32 _ _ | x, .call 19 _ _ => some x
  | _, _ => none

def capture (h : Header M) : Option (Snapshot M) :=
  let events := MirView.trace body_registerRead [0, 0, 0, 0]
  match events.bind (MirView.fold (register (pairAt h)) .start) with
  | some (.complete s) => some s
  | _ => none

def guard : MirView.Service Nat
  | n, .call 7 _ [.result 5, .result 6, .field (.input 1) 1] => some (n + 1)
  | n, .call 5 _ _ | n, .call 6 _ _ | n, .branch _ _ | n, .returned _ => some n
  | _, _ => none

def destructor :=
  (MirView.trace body_guardDrop [0, 1]).bind (MirView.fold guard 0)

def Law :=
  Acquiring ∧ Releasing ∧ Local ∧ Index ∧
  destructor = some 1 ∧
  ∀ (M : Type) (h : Header M), capture h = some (latest h).user ∧
    capture h = ReadCode.observe h

end MVCC.ReaderCalls
