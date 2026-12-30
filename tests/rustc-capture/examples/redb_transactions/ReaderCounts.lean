-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderCalls

namespace MVCC.ReaderCounts

open MirEvidenceTxReadMir
open Readers

-- Extensional contents of State::live_read_transactions. A zero value
-- would keep an id in keys() and alter the oldest-reader query. Model
-- the absence of such a key explicitly. The mutex protects the full map.
abbrev Entries := Nat → Option Nat

structure Other where
  active : Nat → Nat
  persistent : Nat → Nat

variable {M : Type}

def present : Nat → Option Nat
  | 0 => none
  | n + 1 => some (n + 1)

def total (r : Readers M) (p : Other) (id : Nat) :=
  count r id + p.active id + p.persistent id

def live (r : Readers M) (p : Other) : Entries :=
  fun id => present (total r p id)

def atKey (a : Entries) (id : Nat) (op : Nat → Option Nat) : Option Entries :=
  (op ((a id).getD 0)).map fun n k => if k = id then present n else a k

def execute (b : MirView.Body) (ds : List Nat) (n : Nat) :=
  (MirView.trace b ds).bind (MirView.fold ReadCode.effect n)

-- The caller already knows that the count must be positive. Delete the
-- entry on the zero path. Both paths are checked in ReferencePaths.
def decrement (n : Nat) :=
  execute body_decrement [if n = 1 then 1 else 0] n

-- The two callers both pass their input id to decrement_reference_count.
-- Resolve the nested call before interpreting another store.
def changeCount : MirView.Service Nat
  | n, .call _ "transaction_tracker::State::decrement_reference_count"
      [.input 1, .input 3] => decrement n
  | n, event => ReadCode.effect n event

def add (persistent n : Nat) : Option Nat :=
  (ReadCode.activeLocks (n + 1) persistent).bind fun active =>
    let ds := if active = 1 then [1, 0] else [0]
    (MirView.trace body_addRef ds).bind (MirView.fold changeCount n)

def compensate (n : Nat) :=
  (MirView.trace body_addRef [1, 1]).bind (MirView.fold changeCount n)

def remove (persistent n : Nat) : Option Nat :=
  (ReadCode.previous n).bind fun after =>
    (ReadCode.activeLocks after persistent).bind fun active =>
      (MirView.trace body_removeRef [if active = 0 then 1 else 0]).bind
        (MirView.fold changeCount n)

def deallocate (persistent : Nat) : MirView.Service Nat
  | n, .call 3 _ [.result 2, .input 2, .input 3] => remove persistent n
  | n, .call 0 _ _ | n, .call 1 _ _ | n, .call 2 _ _
  | n, .drop (.result 1) | n, .returned _ => some n
  | _, _ => none

def last (persistent n : Nat) :=
  match ReaderCalls.destructor with
  | some 1 => (MirView.trace body_deallocate []).bind
      (MirView.fold (deallocate persistent) n)
  | _ => none

def pin (p : Other) (id : Nat) (a : Entries) :=
  atKey a id (add (p.persistent id))

def unpin (p : Other) (id : Nat) (a : Entries) :=
  atKey a id (last (p.persistent id))

-- The Arc drops its inner guard exactly when the last strong reference
-- leaves. A single object can own several strong references.
def dropOwners (g : Registration M) (h : Handle) :=
  if strong g.users = strong [h] then 1 else 0

def drop (p : Other) (a : Entries) (g : Registration M) (h : Handle) :=
  if dropOwners g h = 1 then unpin p g.snap.id a else some a

def Acquires (r : Readers M) (p : Other) (s : Snapshot M) :=
  pin p s.id (live r p) = some (live (install r s) p) ∧
  (pin p s.id (live r p)).bind (unpin p s.id) = some (live r p)

def Shares (r : Readers M) (p : Other) (i : Nat) (g : Registration M)
    (k : Kind) :=
  Attached r (attach r i g k) i g k ∧
  live (attach r i g k) p = live r p ∧
  strong (extended r g k).users = strong g.users + strong [⟨r.next, k⟩]

def Releases (r : Readers M) (p : Other) (i : Nat) (g : Registration M)
    (h : Handle) :=
  let t := release r i g h
  Released r t i g h ∧
  strong g.users = strong (rest g h) + strong [h] ∧
  dropOwners g h = (if (rest g h).isEmpty then 1 else 0) ∧
  drop p (live r p) g h = some (live t p)

def Law :=
  (∀ n, compensate n = some n ∧ decrement (n + 1) = some n) ∧
  (∀ n k, add k (n + k) = some (n + k + 1) ∧
    last k (n + k + 1) = some (n + k)) ∧
  ∀ (M : Type) (r : Readers M) (p : Other), Valid r →
    (∀ s, Acquires r p s) ∧
    ∀ i g h, r.active i = some g → h ∈ g.users →
      Releases r p i g h ∧
      (∀ k, dependent h.kind k → Shares r p i g k) ∧
      ∀ op : Output, h.kind.role = op.parent →
        Delivered r i g op ∧ live (collect r i g op.kinds) p = live r p

end MVCC.ReaderCounts
