-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Path

namespace MVCC.Cow.Directory
open Gates Pages

-- One writer, without a ledger drain or publication between reservation
-- and flush. The list records page numbers returned by allocations,
-- irreversible transfers and successful in-place insertion gates.
-- It is a history, so an entry can outlive its original allocation.
-- A free, a skipped ancestor and a general write add no evidence.
inductive Edits (c : Scope) (base : Heap) : Heap → List Nat → Prop where
  | nil : Edits c base base []
  | alloc {i xs} (prev : Edits c base i xs)
      (p : Nat) (raw : Blob) (fresh : Fresh i.store p) (size : Shape c.size p raw) :
      Edits c base (reserve c i p raw) (p :: xs)
  | transfer {i xs} (prev : Edits c base i xs)
      (p : Nat) (live : Live i.store p) (new : p ∉ i.ledger.members)
      (off : ¬Reach c.links i.store c.roots p) :
      Edits c base (adopt c i p) (p :: xs)
  | insert {i xs} (prev : Edits c base i xs)
      (p : Nat) (raw : Blob) (site : Site) (fit : Bool)
      (kind : site = Site.insert ∨ site = .insertParent)
      (gate : choose c i p site fit = some .edit)
      (size : capacity c.size p = raw.length) :
      Edits c base (overwrite i p raw) (p :: xs)
  | write {i xs} (prev : Edits c base i xs)
      (p : Nat) (raw : Blob) (test : Own c i p) (size : capacity c.size p = raw.length) :
      Edits c base (overwrite i p raw) xs
  | free {i xs} (prev : Edits c base i xs)
      (p : Nat) (test : i.ledger.retire p = some .freed) :
      Edits c base (release i p) xs

-- Interpret the header returned by expect and the page number returned
-- by child_for_key. The latter is decoded from the *current* bytes.
open Flow PathMir in
def root (p : Nat) : Option Nat :=
  match sectionEvents putInPlace 0 3 [] [0, 1] with
  | some [.call 0 _ [.field (.input 1) 0, _],
      .call 1 _ [.field (.input 1) 1, .field (.result 0) 0], .stopped 3] => some p
  | _ => none

abbrev Lookup := Blob → Blob → Option Nat

open Flow PathMir in
def child (next : Lookup) (key raw : Blob) : Option Nat :=
  match sectionEvents replaceInPlace 0 33 [1, 2] [29, 30, 31] with
  | some [.call 29 _ [.input 2, _], .call 30 _ [.result 29, .input 3],
      .call 31 _ [.field (.input 1) 1, .field (.result 30) 1], .stopped 33] =>
    next key raw
  | _ => none

-- M3 supplies a finite, valid search path for this key, the size
-- constraint on its new value, and the structural origin of the nodes.
-- A skipped ancestor must trace back to an earlier reservation. A
-- callback can change either tree, including sharing or splitting the
-- directory leaf. It must retain each node of the reselected path
-- from the old path or supply it through its own edit history.
inductive Search (next : Lookup) (key : Blob) (s : Store) :
    Nat → List Nat → Prop where
  | leaf {p raw} (read : s p = some raw) (endOfPath : next key raw = none) :
      Search next key s p [p]
  | branch {p q raw ps} (read : s p = some raw) (follow : next key raw = some q)
      (rest : Search next key s q ps) : Search next key s p (p :: ps)

structure Flush (c : Scope) (next : Lookup) (key : Blob)
    (base i j : Heap) (p q : Nat) (before after : List Nat) : Prop where
  reserved : Search next key i.store p before
  current : Search next key j.store q after
  history : ∃ xs ys, Edits c base i xs ∧ Edits c i j ys ∧
    (∀ n, n ∈ before → n ∈ xs) ∧ (∀ n, n ∈ after → n ∈ before ∨ n ∈ ys)

-- These are preconditions for get_page_mut at the current root and
-- every recursive acquisition. They hold before the helper's assertion.
def Permission (c : Scope) (j : Heap) (p : Nat) :=
  p ∈ j.ledger.members ∧ Own c j p ∧ Writable c j p ∧
    choose c j p .replaceOnly true = some .edit

def Granted (c : Scope) (next : Lookup) (key : Blob) (base j : Heap)
    (q : Nat) (after : List Nat) :=
  Run c base j ∧ Safe c j ∧ Preserves c.links c.roots base.store j.store ∧
    root q = some q ∧ Permission c j q ∧
    (∀ n, n ∈ after → Permission c j n) ∧
    ∀ n raw t, n ∈ after → j.store n = some raw → next key raw = some t →
      child next key raw = some t ∧ Permission c j t

def Law :=
  (∀ p, root p = some p) ∧ (∀ next k raw, child next k raw = next k raw) ∧
  ∀ c next key base i j p q before after, Safe c base →
    Flush c next key base i j p q before after →
      Granted c next key base j q after

end MVCC.Cow.Directory
