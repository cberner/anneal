-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SpliceSpec
import BatchWriteSpec

namespace TreeFlow.Packing
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget

-- The buffer interface exposes the borrowed key and value at each
-- index. Model the contents independently of the packing decisions.
def buffer (xs : List Entry) := Data.vector (xs.map entryPair)
def count (xs : List Entry) :=
  Event.call Site.bufferedCount [buffer xs] (.word xs.length)
def fetch (xs : List Entry) (i : Nat) (x : Entry) :=
  Event.call Site.entryAt [buffer xs, .word i] (entryPair x)
def bytes (x : Entry) := x.1.length + x.2.length

def ranges {α : Type} (i : Nat) : List (List α) → List Data
  | [] => []
  | xs :: more => .range i (i + xs.length) :: ranges (i + xs.length) more

def args (c : Config) (all : List Entry) :=
  [buffer all, width c.keyWidth, width c.valueWidth, .word c.pageSize]

def test (c : Config) (n size : Nat) (required : Prop) :=
  Event.call Site.splitRequired
    [.word n, .word size, width c.keyWidth, width c.valueWidth, .word c.pageSize]
    (.test required)

noncomputable def scan (c : Config) (all : List Entry) :
    List Entry → List Entry → Nat → List Event
  | _, [], _ => []
  | xs, x :: ys, i =>
    let more := xs ++ [x]
    let needs := 1 < more.length ∧
      (c.pageSize < leafSize c more ∨ 65535 < more.length)
    fetch all i x :: test c more.length (payload more) needs ::
      scan c all (if needs then [x] else more) ys (i + 1)

def LeafPlan (c : Config) (xs : List Entry) :=
  Trace body_118 (args c xs) (count xs :: scan c xs [] xs 0)
    (.vector (ranges 0 (Splice.leaves c [] xs)))

def pushes (all : List Entry) : List Entry → Nat → List Event
  | [], _ => []
  | x :: xs, i =>
    fetch all i x :: Event.call Site.pushPair
      [leafBuilder, .bytes x.1, .bytes x.2] unit :: pushes all xs (i + 1)

def fillArgs (c : Config) (all : List Entry) (i j : Nat) :=
  [allocator c, tracking, buffer all, .range i j,
    width c.keyWidth, width c.valueWidth]

def Fill (c : Config) (all xs : List Entry) (i : Nat) :=
  Trace body_121 (fillArgs c all i (i + xs.length))
    (newLeaf c xs.length :: pushes all xs i) leafBuilder

def Inputs (c : Config) (xs : List Entry) :=
  xs.length < 2 ^ 63 ∧ Pairs xs ∧ ordered c xs ∧
    Width c.keyWidth (xs.map Prod.fst) ∧ Width c.valueWidth (xs.map Prod.snd)

-- Each planned range reads exactly this contiguous sublist, with
-- enough entries for the builder to match the count it was given.
def GreedyLaw : Prop :=
  ∀ c xs, Inputs c xs → LeafPlan c xs ∧
    ∀ before chunk rest, xs = before ++ chunk ++ rest →
      Fill c xs chunk before.length ∧
      (∀ i x, chunk[i]? = some x → xs[before.length + i]? = some x)

end TreeFlow.Packing
