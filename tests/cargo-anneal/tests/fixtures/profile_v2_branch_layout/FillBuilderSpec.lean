-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FillBoundsSpec
import DispatchCodeSpec
import BuilderGateSpec
import LeafDivisionSpec
import BatchInsertSpec
import LiftBuildSpec
import LevelBuildSpec

namespace FillBounds
open Spec TreeFlow BuilderBudget PageLog Dispatch

-- Every path uses the same count, byte total, cut and widths for the
-- size test, the builder calls and the writes. LeafDivision.Calls
-- includes both allocation requests and the adjacent separator inputs.
def DecideLeaf (c : Config) (xs : List Entry) :=
  Gate.LeafTest c xs.length (payload xs) ∧ Gate.Leaf c xs ∧
  PairPlan c xs (Spec.pack c xs) ∧
  (¬Rebuild.divide c xs → Ordinary c xs ∧ Dispatch.Leaf c xs) ∧
  (Rebuild.divide c xs → LeafDivision.Calls c xs ∧
    Cut c xs (xs.take (Rebuild.cut xs)) (xs.drop (Rebuild.cut xs)))

def BuildLeaves : Prop :=
  (∀ c xs, Rebuild.Fit c xs → DecideLeaf c xs ∧
    ∀ d s, Supported c → Disjoint d → Present c s d → Rebuild.Packed c d s xs) ∧
  ∀ a d s x kv l r, LeafCall.Base a d s (Rebuild.source x kv l r) →
    Pairs (Rebuild.source x kv l r) → LeafEdit.gap a.c l r a.k →
    l.length = x.i → x.Build a kv →
    Rebuild.Created a x kv l r d s ∧ DecideLeaf a.c (Rebuild.update a l r)

-- Splitting a branch promotes exactly one key. A branch with one or
-- two keys cannot split. A key-count split has no payload balance
-- requirement, so even a non-singleton half can exceed one page.
def DecideBranch (c : Config) (b : Parts) :=
  let a : BranchArgs := ⟨c.keyWidth, b.pages, b.keys, nodeSum b.nodes⟩
  let split := splitBranch c b.keys.length b.keys.flatten.length
  let i := Lift.mid b
  let l := Lift.leftKeys b
  let r := Lift.rightKeys b
  0 < b.keys.length ∧ Gate.Branch c a ∧
  (¬split → b.keys.length ≤ 65535 ∧
    (b.keys.length ≤ 2 ∨ b.size c ≤ c.pageSize) ∧ a.Single) ∧
  (split → a.Split ∧ 0 < l.length ∧ l.length ≤ 65535 ∧
    0 < r.length ∧ r.length ≤ 65535 ∧
    (b.pages.take (i+1)).length = l.length + 1 ∧
    (b.pages.drop (i+1)).length = r.length + 1 ∧
    ∃ k, b.keys[i]? = some k ∧ b.keys = l ++ k :: r ∧
      BranchBuild.size c.keyWidth l + BranchBuild.size c.keyWidth r +
        (offsetBytes 1 c.keyWidth.isSome + k.length) = b.size c + 8)

def BuildBranches : Prop :=
  (∀ c b, Lift.Fits c b → b.keys ≠ [] → DecideBranch c b ∧
    ∀ d s, Supported c → Disjoint d → Present c s d → Lift.Packed c b d s) ∧
  ∀ (b : Lift.Add) d s, Lift.Base b.l d s → Keys b.a.ks → b.r.left.1.valid →
    b.y.1.valid → Grow.Key b.l.c b.k →
    DecideBranch b.l.c b.parts ∧ Lift.Packed b.l.c b.parts d s ∧
      (¬b.split → ∀ p, Lift.grow b p) ∧
      (b.split → ∃ k, b.parts.keys[Lift.mid b.parts]? = some k ∧
        ∀ p q, Lift.promote b p q k)

-- Each run is checked against the exact ranges seen by the loops.
-- On a sparse tail the last build is a forced split even when the
-- ordinary split test would give a different answer.
def LeafBatches : Prop :=
  ∀ c xs, Packing.Inputs c xs →
    let groups := Packing.batches c xs
    Packing.LeafPlan c xs ∧ LeafRun c xs ∧
    (∀ ys, ys ∈ groups → Dispatch.Leaf c ys) ∧
    (∀ pre a b, Splice.leaves c [] xs = pre ++ [a,b] →
      leafSize c b < Nat.div c.pageSize 3 →
      LeafDivision.Calls c (a ++ b)) ∧
    ∀ gs sep, Packing.Replacement c xs gs sep ∧
      ∀ d s, Supported c → Disjoint d → Present c s d →
        Packing.Grants c gs d 0 groups → Verified c d s (Packing.writes gs 0 groups)

def BranchBatches : Prop :=
  ∀ c xs, Level.Inputs c xs →
    let groups := Level.batches c xs
    BranchRun c xs ∧ groups.length < xs.length ∧
    (∀ ys, ys ∈ groups →
      let keys := ys.dropLast.map Splice.Arm.key
      let a : BranchArgs :=
        ⟨c.keyWidth, ys.map Splice.Arm.p, keys, nodeSum (ys.map fun y => (y.p, y.sum))⟩
      used c ys = BranchBuild.size c.keyWidth keys ∧ a.Single) ∧
    ∀ gs, Level.Build c xs gs ∧
      ∀ d s, Supported c → Disjoint d → Present c s d →
        Level.Grants c gs d 0 groups → Verified c d s (Level.writes gs 0 groups)

end FillBounds
