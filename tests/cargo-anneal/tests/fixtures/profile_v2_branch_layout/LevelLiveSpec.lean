-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LevelBuildSpec

namespace TreeFlow.Level
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget
open Splice (Arm)
open Packing (ranges)

open Packing (Supply)

-- Bounds come from the old parent, the leaf separator policy, or
-- the greatest key of a replacement. A known final bound must still
-- be encodable. A higher level may place a child to its right.
def Suitable (c : Config) (x : Arm) :=
  x.p.valid ∧ ∀ key, x.k = some key → Grow.Key c key

def Sound (c : Config) (xs : List Arm) := ∀ x, x ∈ xs → Suitable c x
def Complete (xs : List Arm) := ∀ x, x ∈ xs → x.k = some x.key

structure Live (c : Config) (xs : List Arm) : Prop where
  one : xs ≠ []
  small : xs.length < 2 ^ 63
  sound : Sound c xs
  known : Known xs

noncomputable def parents (c : Config) (xs : List Arm) (gs : Supply) :=
  promote gs 0 (batches c xs)

noncomputable def changes (c : Config) (xs : List Arm) (gs : Supply) :=
  writes gs 0 (batches c xs)

def Built (c : Config) (d : Directory) (s : Store) (xs : List Arm) (gs : Supply) :=
  Build c xs gs ∧ Verified c d s (changes c xs gs) ∧
    Live c (parents c xs gs) ∧ (parents c xs gs).length < xs.length

def Progress : Prop :=
  ∀ c d s xs gs, Supported c → Disjoint d → Present c s d →
    Live c xs → 2 ≤ xs.length → Grants c gs d 0 (batches c xs) →
    Built c d s xs gs

end TreeFlow.Level
