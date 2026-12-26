-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FillBuilderSpec
import WindowContractSpec
import NearLawSpec

namespace FillBounds
open Spec TreeFlow BuilderBudget PageLog TreeFlow.Repair

-- Check the strict threshold on the surviving pairs measured from
-- the old bytes. At equality a nonempty leaf can be rebuilt in place.
def Erase : Prop :=
  ∀ c d s p xs page ids, Supported c → Disjoint d → Present c s d →
    d p = some (.leaf xs) → s p = some page → ids ≠ [] →
    LeafErase.Legal xs.length ids →
    let ys := LeafErase.survivors ids 0 xs
    let choice := disposition c ys.length (payload ys)
    PlanDelete.Threshold c ys.length (payload ys) ∧
    PlanDelete.Chosen c page ids ys.length (payload ys) ∧
    (choice = .delete ↔ ys = []) ∧
    (choice = .merge ↔ ys ≠ [] ∧ leafSize c ys < Nat.div c.pageSize 3) ∧
    (choice = .rebuild ↔ ys ≠ [] ∧ Nat.div c.pageSize 3 ≤ leafSize c ys)

-- The parent chooses its right neighbor for slot zero, otherwise
-- the left. The slot order in the model is the order of the writes.
noncomputable def repaired (a : Leaves) (xs ys : List Entry) :=
  if a.p.i < a.p.neighbor then Spec.repair a.c true xs ys
  else Spec.repair a.c false ys xs

def Siblings : Prop :=
  ∀ (a : Leaves) d s xs db t ys, a.Saved d s xs → a.Available db t ys →
    Pairs xs → Pairs ys → ordered a.c (a.union xs ys) →
    let kept := a.cut.survivorsOf xs
    let both := a.union kept ys
    a.p.Adjacent ∧ LeafCount kept ∧ leafSize a.c kept < Nat.div a.c.pageSize 3 ∧
    (a.large ↔ ys.length = 1 ∧ a.c.pageSize ≤ leafSize a.c ys) ∧
    (absorbs a.c kept ys = true ↔ ¬a.large) ∧
    (a.large → a.Isolated db t xs ∧ repaired a kept ys =
      if a.p.i < a.p.neighbor then [kept, ys] else [ys, kept]) ∧
    (¬a.large → a.Combined db t xs ys ∧ repaired a kept ys = Spec.pack a.c both ∧
      DecideLeaf a.c both)

-- A contiguous replacement may have no remaining sibling. In that
-- case, or when the neighbor is a large singleton, a sparse result is
-- legal. An empty replacement just removes its old child slots.
def Windows : Prop :=
  ∀ w : Window.Work, ∀ d s, w.Inputs d s →
    let i := if w.p.i = 0 then w.hi else w.p.i - 1
    w.selected = (if i < w.p.n ∧ absorbs w.c w.rows (w.old i) = true then
      w.extend i else w.initial) ∧
    LeafRun w.c w.selected.rows ∧ Packing.LeafPlan w.c w.selected.rows ∧
    (Packing.Grants w.c w.grants d 0 w.plan →
      Window.Leaves w d s ∧ w.Counts ∧ w.Outcomes d s)

-- Removing the last separator hands the only child up. Otherwise the
-- parent combines a pending branch with its sibling, in slot order,
-- and rechecks both split predicates before allocating.
def JoinedBranch (a : Pair) (b : Parts) (d : Directory) (s : Store) :=
  a.Ready d s b ∧ DecideBranch a.p.c (a.join b)

def BranchSiblings : Prop :=
  ∀ (a : Pair) d s, a.Access d s → a.p.Adjacent ∧
    (∀ x : Child, x.1.valid → JoinedBranch a (Pair.root x) d s ∧
      a.choices (a.start x) (a.one x) (Pair.root x)) ∧
    ∀ b, Parts.Fits a.p.c b → JoinedBranch a b d s ∧
      a.choices (a.partialGroup b) (a.group b) b

-- There is no peer at the root. A partial leaf or branch is built
-- there even on a shortfall. An empty tree needs no page at all.
def Roots : Prop :=
  (∀ c, Finish.Empty c) ∧
  (∀ c x n, Finish.Promote x c.pageSize ∧ Finish.Collapse c x n) ∧
  Finish.LeafLaw ∧
  ∀ c b, Supported c → Parts.Fits c b → b.keys ≠ [] →
    (b.size c < Nat.div c.pageSize 3 →
      Finish.PartialResult b c ∧ ∀ q n, Finish.FinishBranch b c q n) ∧
    (Nat.div c.pageSize 3 ≤ b.size c → ∀ q, Finish.FullResult b c q) ∧
    ∀ d s q old, Disjoint d → Present c s d →
      Storage c d q old (b.size c) → Finish.Extra c b →
      Verified c d s [⟨q, b.build old⟩]

end FillBounds
