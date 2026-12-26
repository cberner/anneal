-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TreeEffectSpec
import SingleFlowSpec

namespace TreeFlow.Cut
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

def survivorsOf (a : Cut) (xs : List Entry) := survivors a.ids 0 xs

def requests (a : Cut) (xs : List Entry) (single allow own : Bool) (old : Bytes)
    (d : Disposition) : List Request :=
  if fast allow own d then [⟨a.p, .erase xs a.ids single⟩]
  else match d with
    | .rebuild =>
      [⟨a.q, .buildLeaf old (a.survivorsOf xs)⟩, ⟨a.p, .retire⟩]
    | _ => [⟨a.p, .retire⟩]

def Grant (a : Cut) (d : Directory) (allow own : Bool) (old : Bytes) :=
  a.choice = .rebuild → fast allow own a.choice = false →
    Storage a.c d a.q old (keyStart a.c a.kept + a.bytes)

-- A merge returns the source image and a selector. The parent uses
-- that image after the store has retired the page number. Rebuild
-- either writes in place or emits a new page before retiring the old.
def Law : Prop :=
  ∀ a : Cut, ∀ d s xs, Supported a.c → Disjoint d → Present a.c s d →
    d a.p = some (.leaf xs) → s a.p = some a.page → a.ids ≠ [] →
    Legal xs.length a.ids →
    let ys := a.survivorsOf xs
    a.Execution ∧
    (∀ i, a.ids = [i] → Single.Execution ⟨a.c, a.p, a.page, i, a.q⟩) ∧
    a.kept = ys.length ∧ a.bytes = payload ys ∧
    (a.choice = .delete ↔ ys = []) ∧
    (a.choice = .merge ↔ ys ≠ [] ∧ leafSize a.c ys < Nat.div a.c.pageSize 3) ∧
    ∀ single allow own old, (single = true → ∃ i, a.ids = [i]) →
      a.Grant d allow own old →
      Verified a.c d s (a.requests xs single allow own old a.choice)

end TreeFlow.Cut
