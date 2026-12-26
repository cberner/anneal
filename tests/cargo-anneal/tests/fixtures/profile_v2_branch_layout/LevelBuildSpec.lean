-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LevelSpec

namespace TreeFlow.Level
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget
open Splice (Arm)
open Packing (ranges)

def trimCall (front : List (List Arm)) (a b : List Arm) :=
  Event.call Site.earlier [.vector (ranges 0 (front ++ [a,b]))]
    (.vector (ranges 0 front))

inductive Tweak : List (List Arm) → List Event → Prop where
  | one (xs) : Tweak [xs] []
  | same (front a b) (many : b.length ≠ 1) : Tweak (front ++ [a,b]) []
  | fix (front a b) (single : b.length = 1) :
    Tweak (front ++ [a,b]) [trimCall front a b]

def prepared (c : Config) (all : List Arm) (rs : List Data) (out : Data) :=
  Run body_124 out 63 (Dispatch.pack
    [(1, helper c), (2, vector all), (10, .vector rs)])

end TreeFlow.Level

namespace TreeFlow.Level
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget
open Splice (Arm)
open Packing (ranges)

open Packing (Supply)

def enqueue (x : Arm) := pushChild (x.p, x.sum)

def giveKeys : List Arm → List Event
  | [] => []
  | x :: xs => separator x :: pushKey Site.pushSlice x.key :: giveKeys xs

def owned (k : Option Bytes) := Event.call Site.ownBound [opt k] (opt k)

def formed (xs : List Arm) (p : Page) : Arm := ⟨p, stale, (right xs).k⟩

def promote (gs : Supply) : Nat → List (List Arm) → List Arm
  | _, [] => []
  | k, xs :: more => formed xs (gs k).p :: promote gs (k + 1) more

def send (c : Config) (gs : Supply) : Nat → List (List Arm) → List Event
  | _, [] => []
  | k, xs :: more =>
    .call Site.keyWidth [] (width c.keyWidth) :: Branch.create c xs.length ::
      (xs.map enqueue ++ (giveKeys xs.dropLast ++ (Branch.build (gs k).p ++
        owned (right xs).k :: send c gs (k + 1) more)))

def write (g : Rebuild.Grant) (xs : List Arm) : Request :=
  let sums := nodeSum (xs.map fun x => (x.p, x.sum))
  ⟨g.p, .buildBranch g.buf (xs.map Arm.p) (xs.dropLast.map Arm.key) sums⟩

def writes (gs : Supply) : Nat → List (List Arm) → List Request
  | _, [] => []
  | k, xs :: more => write (gs k) xs :: writes gs (k + 1) more

def Grants (c : Config) (gs : Supply) : Directory → Nat → List (List Arm) → Prop
  | _, _, [] => True
  | d, k, xs :: more =>
    let ks := xs.dropLast.map Arm.key
    Storage c d (gs k).p (gs k).buf (BranchBuild.size c.keyWidth ks) ∧
      Narrow.BranchSuccess c ks ∧
      Grants c gs (PageLog.advance d (write (gs k) xs)) (k + 1) more

noncomputable def batches (c : Config) (all : List Arm) :=
  Splice.repairTail (Splice.branches c [] all)

def Build (c : Config) (xs : List Arm) (gs : Supply) :=
  let plan := batches c xs
  ∃ es, Tweak (Splice.branches c [] xs) es ∧
    Trace body_124 (args c xs) (inspect c xs ++ (es ++ send c gs 0 plan))
      (success (vector (promote gs 0 plan)))

-- Branch packing needs every separator except the last, which may
-- be absent. All checksums are copied, even across a repaired cut.
def Law : Prop :=
  (∀ x : Arm, x.k = some x.key → Bound x) ∧
  ∀ c xs, Inputs c xs →
    let plan := batches c xs
    plan.flatten = xs ∧
    (∀ ys, ys ∈ plan → 2 ≤ ys.length ∧ ys.length ≤ 65536) ∧
    ∀ gs, Build c xs gs ∧
      (promote gs 0 plan).length = plan.length ∧ plan.length < xs.length ∧
      ∀ d s, Supported c → Disjoint d → Present c s d → Grants c gs d 0 plan →
        Verified c d s (writes gs 0 plan)

end TreeFlow.Level
