-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TailSpec

namespace TreeFlow.Packing
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget

abbrev Supply := Nat → Rebuild.Grant
abbrev Separator := Bytes → Bytes → Bytes

def firstOf (xs : List Entry) := xs.head?.getD ([], [])
def lastOf (xs : List Entry) := xs.getLast?.getD ([], [])

def bound (sep : Separator) (x : Entry) : List Entry → Bytes
  | [] => x.1
  | y :: _ => sep x.1 y.1

def stamped (x : Splice.Child) := Data.fields [num x.1, .bytes x.2]

noncomputable def stamps (sep : Separator) (gs : Supply) :
    Nat → List (List Entry) → List Splice.Child
  | _, [] => []
  | k, xs :: more =>
    ((gs k).p, bound sep (lastOf xs) more.flatten) :: stamps sep gs (k + 1) more

def writes (gs : Supply) : Nat → List (List Entry) → List Request
  | _, [] => []
  | k, xs :: more => (gs k).make xs :: writes gs (k + 1) more

def Grants (c : Config) (gs : Supply) :
    Directory → Nat → List (List Entry) → Prop
  | _, _, [] => True
  | d, k, xs :: more =>
    (gs k).Fits c d xs ∧ Grants c gs (PageLog.advance d ((gs k).make xs)) (k + 1) more

def tagEvents (sep : Separator) (all : List Entry) (i : Nat) (x : Entry) :
    List Entry → List Event
  | [] => []
  | y :: _ => [fetch all i y, LeafCall.separator x.1 y.1 (sep x.1 y.1)]

def filled (c : Config) (all xs : List Entry) (i : Nat) :=
  Event.call Site.fill (fillArgs c all i (i + xs.length)) leafBuilder

def placed (c : Config) (all xs : List Entry) (i : Nat) (p : Page) :=
  [filled c all xs i, .call Site.buildLeaf [leafBuilder] (success (writable p)),
   fetch all (i + xs.length - 1) (lastOf xs)]

noncomputable def splitEvents (c : Config) (all xs : List Entry) (i : Nat)
    (p q : Page) (sep : Separator) :=
  let j := Rebuild.cut xs
  let key := sep (lastOf (xs.take j)).1 (firstOf (xs.drop j)).1
  [filled c all xs i, Rebuild.sibling p q key, Rebuild.built p, Rebuild.built q,
   fetch all (i + xs.length - 1) (lastOf xs),
   .call Site.ownBytes [.bytes (lastOf xs).1] (.bytes (lastOf xs).1)]

noncomputable def makeLeaves (c : Config) (all tail : List Entry)
    (gs : Supply) (sep : Separator) : Nat → Nat → List (List Entry) → List Event
  | k, i, [] =>
    if tail.isEmpty then [] else splitEvents c all tail i (gs k).p (gs (k+1)).p sep
  | k, i, xs :: more =>
    let j := i + xs.length
    placed c all xs i (gs k).p ++ tagEvents sep all j (lastOf xs) (more.flatten ++ tail) ++
      Rebuild.built (gs k).p :: makeLeaves c all tail gs sep (k + 1) j more

noncomputable def batches (c : Config) (xs : List Entry) :=
  Splice.balance c (Splice.leaves c [] xs)

def reply (ps : List Splice.Child) := success (.vector (ps.map stamped))

-- The range reads in both passes use the same buffer. Each fill
-- receives a contiguous range. A second pass over the sparse tail
-- does not increment the original total or append to the buffer.
def Replacement (c : Config) (xs : List Entry) (gs : Supply) (sep : Separator) :=
  let greedy := Splice.leaves c [] xs
  let plan := batches c xs
  ∃ front tail es, Tail c xs greedy front tail es ∧
    front.flatten ++ tail = xs ∧ plan = front ++ divided tail ∧
    (tail ≠ [] → 2 ≤ tail.length ∧ tail.length ≤ 131070) ∧
    Trace body_117 (replacementArgs c xs)
      (initialCalls c xs (ranges 0 greedy) ++ (es ++ makeLeaves c xs tail gs sep 0 0 front))
      (reply (stamps sep gs 0 plan))

def ReplacementLaw : Prop :=
  ∀ c xs, Inputs c xs →
    let plan := batches c xs
    plan.flatten = xs ∧
    (∀ ys, ys ∈ plan → ys ≠ [] ∧ ys.length ≤ 65535) ∧
    ∀ gs sep, Replacement c xs gs sep ∧
      (stamps sep gs 0 plan).length = plan.length ∧
      ∀ d s, Supported c → Disjoint d → Present c s d → Grants c gs d 0 plan →
        Verified c d s (writes gs 0 plan)

end TreeFlow.Packing
