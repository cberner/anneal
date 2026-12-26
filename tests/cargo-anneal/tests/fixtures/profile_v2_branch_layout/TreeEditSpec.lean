-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PackingCheckSpec

namespace TreeEdit
open Spec TreeFlow PageLog

-- The directory covers every page reachable before the edit. It may
-- contain other trees. Present authenticates each entry against the
-- bytes independently of its position, height or descendants.
def Tracked (d : Directory) (t : View) :=
  ∀ p, p ∈ t.pages → Cascade.Held d p

def Starts (c : Config) (d : Directory) (s : Store) (h : Nat) (t : View) :=
  RemovePath.Inputs c d s ∧ WellFormedTree c s h t ∧ Tracked d t

-- The directory and bytes agree after the last write. Pages outside
-- the request's footprint retain both their identity and all bytes,
-- including padding and unused space. A fresh allocation need only
-- avoid pages still live at the time of that request.
def Commit (c : Config) (d : Directory) (s : Store) (rs : List Request)
    (ids : List Page) (post : Store → Prop) :=
  Verified c d s rs ∧ Cascade.Protect d rs ids ∧
  ∃ db, PageLog.execute c s rs = some db ∧
    Present c db (final d rs) ∧ Disjoint (final d rs) ∧
    (∀ p, Cascade.Held d p → p ∉ ids → db p = s p ∧ final d rs p = d p) ∧
    post db

-- State the invariant in terms of the stored bytes and the root number
-- returned to the caller. The ordered row sequence also determines the
-- length recorded at the root. Depth counts branches, starting at zero.
def Stored (c : Config) (d : Directory) (s : Store) (h : Nat) (p : Page)
    (xs : List Entry) :=
  ∃ t, t.root = p ∧ t.rows = xs ∧ WellFormedTree c s h t ∧
    t.pages.Pairwise separate ∧ ordered c xs ∧ Tracked d t ∧
    readTree c s (h + 1) p = some t

-- Value returned by the separator callback on the adjacent extrema.
-- Whether this is a legal partition is a proof obligation.
def Boundary (pick : Separator) (l r : List Entry) (k : Bytes) :=
  ∀ a b, l.getLast? = some a → r.head? = some b → k = pick a.1 b.1

end TreeEdit
