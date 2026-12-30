-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderEvents
import Lifetime

namespace MVCC.RangeLog
open Isolation PublicMap
open OrderedCalls (BoundOK)
open GuardOps (State)

-- Keep the range arguments at attachment. A clone copies both
-- arguments and current position. Advancing either copy affects only
-- that handle. Track each pair of registration and owner names.
structure Span where
  lo : Bound
  hi : Bound
  reverse : Bool

structure Position where
  kind : Kind
  span : Span
  prior : List Bool
  items : List (Option Entry)
  done : Bool

def fresh (kind : Kind) (b : Span) : Position := ⟨kind, b, [], [], false⟩

def Position.push (p : Position) (back : Bool) (e : Entry) : Position :=
  { p with prior := p.prior ++ [back], items := p.items ++ [some e] }

abbrev Ledger := Nat → Nat → Option Position
def blank : Ledger := fun _ _ => none

def put (c : Ledger) (i n : Nat) (p : Option Position) : Ledger :=
  fun j m => if j = i ∧ m = n then p else c j m

def ranged (k : Kind) := k = .range ∨ k = .ownedRange

def Quiet : Event Rows → Prop
  | .read (.attach _ _ child) => ¬ranged child.kind
  | .read (.answer _ h _ _) => h.kind = .table
  | .read (.owned ..) | .read (.drop ..) => False
  | _ => True

def Other : Take → Prop
  | .row .. => False
  | _ => True

-- A borrowed complete scan includes exhaustion. An owned row is
-- observed separately, through a call with the recorded prefix.
-- Other transfers neither advance nor reset a range.
inductive Tick (c : Ledger) : Event Rows → Ledger → Prop where
  | quiet {e} (ok : Quiet e) : Tick c e c
  | other {i h op} (unused : c i h.name = none) (opKind : Other op) :
      Tick c (.read (.owned i h op)) c
  | drop {i h} :
      Tick c (.read (.drop i h)) (put c i h.name none)
  | openRange {i parent child} (b : Span) (fromTable : parent.kind = .table)
      (kind : ranged child.kind) (lo : BoundOK b.lo) (hi : BoundOK b.hi) :
      Tick c (.read (.attach i parent child)) (put c i child.name (some (fresh child.kind b)))
  | copy {i parent child p} (found : c i parent.name = some p)
      (r : ranged p.kind) (source : parent.kind = p.kind) (same : child.kind = p.kind) :
      Tick c (.read (.attach i parent child)) (put c i child.name (some p))
  | row {i h p} (back : Bool) (item : Entry) (found : c i h.name = some p)
      (owner : h.kind = .ownedRange) (owned : p.kind = .ownedRange) (openIt : p.done = false) :
      Tick c (.read (.owned i h
        (.row p.span.lo p.span.hi p.span.reverse p.prior back item)))
        (put c i h.name (some (p.push back item)))
  | complete {i h p xs} (found : c i h.name = some p)
      (borrow : h.kind = .range) (kind : p.kind = .range) (openIt : p.done = false) :
      Tick c (.read (.answer i h (.scan p.span.lo p.span.hi p.span.reverse) (.rows xs)))
        (put c i h.name (some { p with done := true }))

inductive Trace (c : Ledger) : List (Event Rows) → Ledger → Prop where
  | nil : Trace c [] c
  | snoc {es d e t} (past : Trace c es d) (op : Tick d e t) :
      Trace c (es ++ [e]) t

def Vacant (c : Ledger) (i : Nat) := ∀ n, c i n = none

-- Each surviving owned position arose from one walk. The suffix
-- may contain writers, other iterators and releases, but no hidden
-- item of this iterator.
def Followed (f : File) (x : State) (i : Nat) (y : State) (n : Nat) (p : Position) :=
  let h : Handle := ⟨n, .ownedRange⟩
  ∃ z es, Walk (api f) x i p.span.lo p.span.hi p.span.reverse p.prior p.items z h ∧
    History (api f) z es y ∧ NoYield i h es

def Checked (f : File) (x : State) (i : Nat) (y : State) (c : Ledger) :=
  ∀ n p, c i n = some p → p.kind = .ownedRange → Followed f x i y n p

def Law :=
  ∀ f x i y es c d, Vacant c i → Trace c es d → History (api f) x es y →
    Checked f x i y d

def Beyond (c : Ledger) (x : State) := ∀ i, x.db.readers.next ≤ i → Vacant c i

def Permits (c : Ledger) (i : Nat) (h : Handle) (q : Query) :=
  h.kind = .table ∨
  (h.kind = .range ∧ ∃ p, c i h.name = some p ∧ p.kind = .range ∧
    p.done = false ∧ q = .scan p.span.lo p.span.hi p.span.reverse)

end MVCC.RangeLog
