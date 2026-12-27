-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Pins
import Path

namespace MVCC.Isolation

-- The table is fixed for a client, including its key comparator and
-- codec. Project a database with multiple tables once per table. The
-- directory lookup starts at the saved user root, even when neither
-- local slot still names it. Project a missing table to an empty map
-- for edits. Failed typed opens return no table handle and no answer.
inductive Bound where
  | unbounded
  | included (key : Blob)
  | excluded (key : Blob)

inductive Query where
  | point (key : Blob)
  | scan (lo hi : Bound) (backward : Bool)

inductive Answer where
  | point (binding : Option Blob)
  | rows (entries : List (Blob × Blob))

-- The left side of a read is an operation on the actual page store.
-- Use eventual success for depth-bounded tree traversals. A small fuel
-- limit, I/O error or missing table cannot stand in for a returned value.
-- The right side sees only the in-order map of the corresponding root.
-- A query traverses the table directly. Resolve its root in a directory
-- for a reader, or use the private binding for a writer.
structure Api (M : Type) where
  config : Reclaim.Config
  table : Table M
  scan : M → Bound → Bound → Bool → List (Blob × Blob)
  resolve : Store → Root → Option Root
  other : Store → Root → Kind → Prop
  tableTree : Store → Root → M → Prop
  tableLinks : Links
  query : Store → Root → Query → Nat → Option Answer
  update : Store → Root → M → Blob → Option Blob → Option Blob →
    Store → Root → M → Prop
  relocate : Store → Root → Store → Root → Prop

variable {M : Type}

def Api.expected (a : Api M) (m : M) : Query → Answer
  | .point k => .point (a.table.lookup m k)
  | .scan lo hi b => .rows (a.scan m lo hi b)

-- none means no typed binding, some none means a present empty
-- table. Opens of a different typed table, an untyped table or a
-- multimap require their own successful directory lookup. They use
-- only the lifetime projection.
def Api.present (a : Api M) (s : Store) (r : Root) :=
  (a.resolve s r).isSome = true

-- The open handle overrides the directory. When it drops, the same
-- binding is read through the pending map until the directory is
-- flushed. M3 needs to interpret just one table at its actual root.
def Api.effective (a : Api M) (s : Store) (r : Root) (pending : Option Root) :=
  pending.getD ((a.resolve s r).getD none)

def Api.represents (a : Api M) (s : Store) (r : Root) :=
  a.tableTree s ((a.resolve s r).getD none)

def Api.privateTree (a : Api M) (s : Store) (r : Root) (pending : Option Root) (m : M) :=
  (pending.isSome = true → a.present s r) ∧
  a.tableTree s (a.effective s r pending) m

def Api.privateFrame (a : Api M) (s t : Store) (r : Root) (pending : Option Root) :=
  Frame a.config.links (seed r) s t ∧
  ∀ p, pending = some p → Frame a.tableLinks (seed p) s t

def Api.admits (a : Api M) (s : Store) (r : Root) : Kind → Prop
  | .value => False
  | .table => a.present s r
  | .otherTable => r.isSome = true ∧ a.other s r .otherTable
  | .untyped => r.isSome = true ∧ a.other s r .untyped
  | .multimap => r.isSome = true ∧ a.other s r .multimap
  | _ => True

def Api.traverse (a : Api M) (s : Store) (r : Root) (q : Query) (v : Answer) :=
  ∃ n, ∀ fuel, n < fuel → a.query s r q fuel = some v

def Api.read (a : Api M) (s : Store) (r : Root) (q : Query) (v : Answer) :=
  a.present s r ∧ a.traverse s ((a.resolve s r).getD none) q v

def Api.inspect (a : Api M) (s : Store) (w : Draft M) (q : Query) (v : Answer) :=
  let r := w.version.user.root
  a.present s r ∧ a.traverse s (a.effective s r w.pending) q v

-- These are local, single-tree obligations. In particular M3 has no
-- assumption about later transactions, pins or reuse. The concrete
-- client proves them with the bundled redb map and tree laws.
structure Laws (a : Api M) : Prop where
  empty : ∀ s, a.resolve s none = none
  stable : ∀ s t r, Frame a.config.links (seed r) s t →
    a.resolve t r = a.resolve s r
  frame : ∀ s t r m, a.represents s r m → Frame a.config.links (seed r) s t →
    a.represents t r m
  keepTable : ∀ s t r m, a.tableTree s r m → Frame a.tableLinks (seed r) s t →
    a.tableTree t r m
  observe : ∀ s r m, a.tableTree s r m →
    ∀ q, a.traverse s r q (a.expected m q)
  update : ∀ s r m k v old t r' m', a.tableTree s r m →
    a.update s r m k v old t r' m' →
    a.tableTree t r' m' ∧ old = a.table.lookup m k ∧
    ∀ key, a.table.lookup m' key =
      if a.table.same key k then v else a.table.lookup m key
  relocate : ∀ s r m t r', a.tableTree s r m → a.relocate s r t r' →
    a.tableTree t r' m

-- Double-ended range iteration. Given the complete ordered range, one request
-- consumes either the front or the back. Both ends return none when
-- exhausted. M3 supplies this local step contract and the iterator's
-- position in the traversal. No claim about a future store is needed.
abbrev Entry := Blob × Blob

def remove (xs : List Entry) (back : Bool) :=
  if back then xs.dropLast else xs.tail

def peek (xs : List Entry) (back : Bool) :=
  if back then xs.getLast? else xs.head?

def answer (xs : List Entry) (prior : List Bool) (back : Bool) :=
  peek (prior.foldl remove xs) back

def consume (xs : List Entry) : List Bool → List (Option Entry)
  | [] => []
  | b :: bs => peek xs b :: consume (remove xs b) bs

-- Successful owned results. Keep the actual returned item in the log
-- along with the call producing it for the selected table. Other
-- tables and multimaps contribute guard ownership only.
inductive Take where
  | get (key value : Blob)
  | row (lo hi : Bound) (rev : Bool) (prior : List Bool) (back : Bool) (entry : Entry)
  | otherGet
  | otherRow (back : Bool)
  | group (back : Bool)
  | item (back : Bool)

def Take.output : Take → Readers.Output
  | .get .. | .otherGet => .point
  | .row _ _ _ _ back _ | .otherRow back => .row back
  | .group back => .group back
  | .item back => .item back

def Take.parent : Take → Kind
  | .otherGet => .otherTable
  | .otherRow _ => .otherOwnedRange
  | op => op.output.parent

def Take.observed (read : Query → Answer → Prop) : Take → Prop
  | .get k v => read (.point k) (.point (some v))
  | .row l h rev bs back e =>
    ∃ xs, read (.scan l h rev) (.rows xs) ∧ answer xs bs back = some e
  | .otherGet | .otherRow _ | .group _ | .item _ => True

def Take.correct (a : Api M) (m : M) : Take → Prop
  | .get k v => some v = a.table.lookup m k
  | .row l h rev bs back e => answer (a.scan m l h rev) bs back = some e
  | .otherGet | .otherRow _ | .group _ | .item _ => True

-- Borrowed observations. Successful owned gets and yielded rows use
-- Take so they cannot bypass the simultaneous guard transfers.
def serves : Kind → Query → Prop
  | .table, _ | .range, .scan .. => True
  | _, _ => False

def Result (a : Api M) (s : Store) (r : Root) (m : M) :=
  ∀ q v, a.read s r q v ↔ a.present s r ∧ v = a.expected m q

def ReadLaw :=
  ∀ M (a : Api M), Laws a → ∀ s r m, a.represents s r m → Result a s r m

end MVCC.Isolation
