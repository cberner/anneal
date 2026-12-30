-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderOwners

namespace MVCC.ReaderOpen

open Readers ReaderCounts MirEvidenceTxReadMir

variable {M : Type}

-- Follow both components through Try::branch, new_read and the public
-- entry. Input 2 of new_read is the tracker. Its input 1 is the id.
def allocated (h : Header M) : Option (Snapshot M) :=
  match MirView.trace body_newRead [], MirView.trace body_allocateRead [0] with
  | some [_, .returned (.op "db::TransactionGuard::Read"
      [.input 2, .input 1, .op "core::prelude::v1::Some" [.result 0]])], some es =>
    match es.reverse with
    | .returned (.op "core::prelude::v1::Ok" [.op "tuple"
        [.result 11, .field (.field (.result 3) 0) 1]]) ::
      .call 11 _ [.field (.field (.result 3) 0) 0, .input 1, .input 2] :: _ =>
      ReaderCalls.capture h
    | _ => none
  | _, _ => none

def arguments (h : Header M) : Option (Snapshot M) :=
  match (MirView.trace body_beginRead [0]).map List.reverse with
  | some (.returned (.result 8) :: .call 8 _
      [.result 11, .field (.field (.result 2) 0) 0,
        .field (.field (.result 2) 0) 1] :: .call 11 _ [.input 1] :: _) =>
    allocated h
  | _ => none

-- Interpret the return of the innermost constructor. A page fault is
-- possible only with Some(root). The error drops resolver, then guard.
def openTree (root : Root) (pageOK : Bool) : Option Bool :=
  let ds := match root with
    | none => [0]
    | some _ => [1, if pageOK then 0 else 1]
  match (MirView.trace body_btree ds).map List.reverse with
  | some (.returned (.op "core::prelude::v1::Ok" [.op "tree_store::btree::Btree"
      [.input 4, .input 3, _, .input 1, .input 2, _, _]]) :: _) => some true
  | some (.returned (.result 6) :: .drop (.input 3) :: .drop (.input 4) :: _) =>
    some false
  | _ => none

def directory (built : Bool) : Option Bool :=
  let ds := if built then [0] else [1]
  match (MirView.trace body_tableTree ds).map List.reverse with
  | some (.returned (.op "core::prelude::v1::Ok" [.op
      "tree_store::table_tree::TableTree" [.field (.result 2) 0, .input 4]]) :: _) =>
    some true
  | some (.returned (.result 6) :: .drop (.input 4) :: _) => some false
  | _ => none

def transaction (built : Bool) : Option Bool :=
  let ds := if built then [0] else [1]
  match (MirView.trace body_transaction ds).map List.reverse with
  | some (.returned (.op "core::prelude::v1::Ok" [.op
      "transactions::ReadTransaction" [.input 1, .field (.result 5) 0]]) :: _) =>
    some true
  | some (.returned (.result 9) :: .drop (.input 1) :: _) => some false
  | _ => none

def opened (root : Root) (pageOK : Bool) :=
  ((openTree root pageOK).bind directory).bind transaction

abbrev Result (M : Type) := Option (Snapshot M) × Entries

def finish (p : Other) (s : Snapshot M) (pageOK : Bool) (a : Entries) :
    Option (Result M) :=
  match opened s.root pageOK with
  | some true => some (some s, a)
  | some false => (unpin p s.id a).map fun b => (none, b)
  | none => none

def beginRead (h : Header M) (p : Other) (a : Entries) (pageOK : Bool) :
    Option (Result M) :=
  (arguments h).bind fun s => (pin p s.id a).bind (finish p s pageOK)

-- These early exits cover even conservative failures. In local mode
-- the transaction byte lock cannot fail. Check its undo path as well.
inductive Fault where
  | header
  | tracker
  | snapshot
  | lock

def decisions : Fault → List Nat
  | .header => [1]
  | .tracker => [0, 1]
  | .snapshot => [0, 0, 1]
  | .lock => [0, 0, 0, 1]

def errorStep : MirView.Service Nat
  | n, .call 18 _ [.result 32, .input 2,
      .field (.field (.result 13) 0) 0, .field (.result 1) 0] => some (n + 1)
  | _, .call 18 _ _ => none
  | n, _ => some n

def attempts (fault : Fault) :=
  match (MirView.trace body_allocateRead [1]).map List.reverse,
      (MirView.trace body_beginRead [1]).bind List.getLast? with
  | some (.returned (.result 7) :: .drop (.input 1) :: _),
      some (.returned (.result 6)) =>
    (MirView.trace body_registerRead (decisions fault)).bind (MirView.fold errorStep 0)
  | _, _ => none

def early (h : Header M) (a : Entries) (fault : Fault) : Option (Result M) :=
  match attempts fault with
  | some 0 => some (none, a)
  | some 1 => (ReaderCalls.pairAt h).bind fun s =>
    (atKey a s.id compensate).map fun b => (none, b)
  | _ => none

def Success (h : Header M) (p : Other) (r : Readers M) (pageOK : Bool) :=
  let s := (latest h).user
  let t := install r s
  beginRead h p (live r p) pageOK = some (some s, live t p) ∧
  acquire r h = some t ∧ Acquired r t s

def Law :=
  ReaderCalls.Law ∧ ReaderCounts.Law ∧ ReaderOwners.Law ∧
  ∀ (M : Type) (h : Header M) (p : Other) (r : Readers M), Valid r →
    (∀ f, early h (live r p) f = some (none, live r p)) ∧
    (∀ ok, ((latest h).user.root = none ∨ ok = true) → Success h p r ok) ∧
    ((latest h).user.root ≠ none →
      beginRead h p (live r p) false = some (none, live r p))

end MVCC.ReaderOpen
