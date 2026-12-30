-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GapCodeSpec

namespace InsertRun
open Spec Dispatch Trusted.MirAst

-- earlier precedes the current leaf. left is the part of that leaf
-- before the opening gap. right includes every successor, even when
-- the nearest one lives in the next leaf. pending is in key order.
structure State where
  descending : Bool
  earlier : List Entry
  left : List Entry
  pending : List Entry
  right : List Entry

def State.buffer (s : State) :=
  if s.descending then s.pending else s.left ++ s.pending

def State.before (s : State) :=
  s.earlier ++ if s.descending then s.left else s.left ++ s.pending

def State.after (s : State) :=
  if s.descending then s.pending ++ s.right else s.right

def State.rows (s : State) := s.before ++ s.after

-- This is the logical edit on acceptance. It describes push_front
-- and push_back on sequences, independently of the deque layout.
def State.push (s : State) (e : Entry) :=
  { s with pending := if s.descending then e :: s.pending else s.pending ++ [e] }

def pair (e : Entry) := Data.fields [.bytes e.1, .bytes e.2]
def key (e : Option Entry) := optional (e.map fun v => .bytes v.1)

def State.receiver (s : State) (previous : Option Entry) :=
  let dir := Data.tagged (if s.descending then 1 else 0) []
  Data.fields [dir, key s.right.head?, key previous,
    .vector (s.buffer.map pair), .word s.pending.length]

def State.repr (s : State) := s.receiver s.before.getLast?

def Peeks (p : Program) (s : State) :=
  call p ends 0 [s.repr] =
    some (if s.descending then Point.absent else optional (s.buffer.getLast?.map pair)) ∧
  call p ends 1 [s.repr] =
    some (if s.descending then optional (s.buffer.head?.map pair) else Point.absent) ∧
  nextKey p s.repr = some (key s.after.head?)

def Rejects (p : Program) (fixed : Bool) (s : State) (k : Bytes) (b : Bool) :=
  call p (services p) (if fixed then 3 else 2) [s.repr, .bytes k] = some (flag b)

noncomputable def cmp (fixed : Bool) :=
  if fixed then compareWords else compareBytes

-- Characterize acceptance against every row, without assuming a legal
-- insertion index. In particular an equal key on either side must fail.
def Between (c : Config) (s : State) (k : Bytes) :=
  (∀ e, e ∈ s.before → c.lt e.1 k) ∧ (∀ e, e ∈ s.after → c.lt k e.1)

def Inserted (c : Config) (s : State) (e : Entry) :=
  let t := s.push e
  t.before = (if s.descending then s.before else s.before ++ [e]) ∧
  t.after = (if s.descending then e :: s.after else s.after) ∧
  t.rows = s.before ++ e :: s.after ∧ ordered c t.rows ∧
  t.rows.length = s.rows.length + 1 ∧ lookup e.1 s.rows = none ∧
  ∀ q, lookup q t.rows = if q = e.1 then some e.2 else lookup q s.rows

structure Law : Prop where
  code : Code
  bytes : ByteLaw
  words : ∀ c, KeyOrder (wordKeys c) compareWords
  peeks : ∀ tb s, Peeks (program tb) s
  checks : ∀ tb fixed c, KeyOrder c (cmp fixed) → ∀ s : State,
    ordered c s.rows → (∀ e, e ∈ s.rows → Point.typed fixed e.1) →
    ∀ k, Point.typed fixed k →
      ∃ b, (∀ out, Rejects (program tb) fixed s k out ↔ out = b) ∧
        (b = false ↔ Between c s k) ∧ (lookup k s.rows ≠ none → b = true) ∧
        (b = false → ∀ v, Inserted c s (k, v))

end InsertRun
