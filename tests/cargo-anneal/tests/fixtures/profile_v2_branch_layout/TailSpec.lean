-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GreedySpec

namespace TreeFlow.Packing
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget

def initialCalls (c : Config) (xs : List Entry) (rs : List Data) : List Event :=
  [.call Site.keyWidth [] (width c.keyWidth),
   .call Site.valueWidth [] (width c.valueWidth),
   .call Site.pageSize [allocator c] (.word c.pageSize),
   .call Site.pack (args c xs) (.vector rs)]

def visits (all : List Entry) : List Entry → Nat → List Event
  | [], _ => []
  | x :: xs, i => fetch all i x :: visits all xs (i + 1)

noncomputable def threshold (c : Config) (xs : List Entry) :=
  Event.call Site.below (budget c xs.length (payload xs) ++ [.word c.pageSize])
    (below c xs.length (payload xs))

def sparse (c : Config) (xs : List Entry) :=
  leafSize c xs < Nat.div c.pageSize 3

def balancedRange (start : Nat) : List Entry → Data
  | [] => absent
  | xs => present (.range start (start + xs.length))

noncomputable def divided (xs : List Entry) :=
  if xs.isEmpty then [] else
    [xs.take (Rebuild.cut xs), xs.drop (Rebuild.cut xs)]

-- Recompute the final range's byte total only if it has a neighbor.
-- When the pair is rebalanced, the ordinary loop excludes both ranges.
inductive Tail (c : Config) (all : List Entry) :
    List (List Entry) → List (List Entry) → List Entry → List Event → Prop where
  | short {plan} (few : plan.length < 2) : Tail c all plan plan [] []
  | keep (front a b) (large : ¬sparse c b) :
    Tail c all (front ++ [a,b]) (front ++ [a,b]) []
      (visits all b (front.flatten.length + a.length) ++ [threshold c b])
  | split (front a b) (small : sparse c b) :
    Tail c all (front ++ [a,b]) front (a ++ b)
      (visits all b (front.flatten.length + a.length) ++
        [threshold c b, .call Site.earlier [.vector (ranges 0 (front ++ [a,b]))]
          (.vector (ranges 0 front))])

def replacementArgs (c : Config) (xs : List Entry) :=
  [helper c, buffer xs]

def plannedLeaves (c : Config) (all : List Entry) (front : List (List Entry))
    (tail : List Entry) (out : Data) :=
  Run body_117 out 33 (Dispatch.pack
    [(1, helper c), (3, width c.keyWidth), (4, width c.valueWidth),
     (5, .word c.pageSize), (7, buffer all), (8, .vector (ranges 0 front)),
     (13, balancedRange front.flatten.length tail)])

end TreeFlow.Packing
