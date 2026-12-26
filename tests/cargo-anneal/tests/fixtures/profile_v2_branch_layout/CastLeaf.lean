-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CastStart
import LeafCastSeries

namespace CastPath
open Spec PageLog TreeFlow TreeFlow.Proposal
open Trusted.MirAst Trusted.MirSemantics

def LeafReturn (prog : Program) (c : Config) (old : Bytes) (xs : List Entry) :=
  CastStart.Returned prog [PageInput.view old, word xs.length,
    PageInput.width c.keyWidth, PageInput.width c.valueWidth,
    word (xs.map Prod.fst).flatten.length] old

def LeafRun (prog : Program) (c : Config) (old : Bytes) (xs : List Entry) :=
  LeafReturn prog c old xs ∧ LeafCast.Success c old xs

def LeafStop (c : Config) (old : Bytes) (xs : List Entry) :=
  65536 ≤ xs.length ∨ (xs.length < 65536 ∧ LeafCast.FirstFailure c old xs)

def LeafWritten (c : Config) (xs : List Entry) :=
  Narrow.Clean (Narrow.leafChecks c xs)

-- Decide the count before following the writes in caller memory.
-- A failed key or value conversion identifies the first rejected row.
theorem leaf {prog : Program} {c : Config} {d : Directory} {p : Page}
    {old : Bytes} {xs : List Entry}
    (spec : LeafNew.specs.property prog) (support : Supported c)
    (grant : Input c d p (.buildLeaf old xs)) :
    CastStart.Leaf c old xs ∧
    ((Ready c d p (.buildLeaf old xs) ∧
      LeafRun prog c old xs ∧ LeafWritten c xs) ∨
     (¬Ready c d p (.buildLeaf old xs) ∧
      ¬LeafRun prog c old xs ∧ LeafStop c old xs)) := by
  obtain ⟨free, buf, ne, count, order, keys, values⟩ := grant
  have start := CastStart.leaf support count buf
  have ctor : LeafReturn prog c old xs ↔ xs.length < 65536 :=
    CastStart.returned (start prog spec)
  refine ⟨start, ?_⟩
  cases Nat.lt_or_ge xs.length 65536 with
  | inr over =>
    have bad := Nat.not_lt_of_ge over
    exact .inr ⟨fun h => bad (Nat.lt_succ_of_le h.2.2.2.1),
      fun h => bad (ctor.mp h.1), .inl over⟩
  | inl small =>
    have inps : LeafCast.Inputs c old xs :=
      ⟨ne, small, keys, values, buf.room, buf.slice⟩
    have casts := (Narrow.leaf c xs ne count (Narrow.capacity buf)).2.2.1
    cases LeafCast.series inps with
    | inl done =>
      obtain ⟨n, ends⟩ := casts.mp ((LeafCast.pass inps).mp done.1)
      exact .inl ⟨⟨free, buf, ne, n, order, keys, values, ends⟩,
        ⟨ctor.mpr small, done.1⟩, done.2⟩
    | inr stopped =>
      exact .inr ⟨fun h => stopped.2.2 (casts.mpr ⟨h.2.2.2.1, h.2.2.2.2.2.2.2⟩),
        fun h => stopped.2.1 h.2, .inr ⟨small, stopped.1⟩⟩

end CastPath
