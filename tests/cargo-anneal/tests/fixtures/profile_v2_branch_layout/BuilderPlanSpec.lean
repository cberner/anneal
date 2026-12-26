-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BuilderLimitSpec
import NarrowPlanSpec
import SpliceSpec

namespace PageLog
open Spec BuilderBudget

-- The request bound matters for a multi-entry page with a variable
-- column, including a page enlarged by the final splice repair.
-- For singletons the stored row bound suffices, even on large pages.
def LeafGrant (c : Config) (xs : List Entry) :=
  ∀ d p old, Fresh d p → Buffer c p old (leafSize c xs) →
    Narrow.LeafSuccess c xs →
    Ready c d p (.buildLeaf old xs)

def BranchGrant (c : Config) (ps : List Page) (ks : List Bytes) :=
  ∀ d p old sums, Fresh d p → Buffer c p old (BranchBuild.size c.keyWidth ks) →
    Narrow.BranchSuccess c ks →
    Ready c d p (.buildBranch old ps ks sums)

-- pack and repair describe ordinary edits and two-page merges. A
-- splice can instead replace any number of adjacent leaves.
def LeafPlan : Prop :=
  ∀ c xs groups, c.pageSize < 4294967296 → Pairs xs → ordered c xs →
    Width c.keyWidth (xs.map Prod.fst) → Width c.valueWidth (xs.map Prod.snd) →
    (Plan c xs groups ∨ groups = Splice.balance c (Splice.leaves c [] xs)) →
    ∀ ys, ys ∈ groups → LeafGrant c ys

def BranchPlan : Prop :=
  ∀ c ps ks, c.pageSize < 4294967296 → Keys ks → childrenValid ps →
    Width c.keyWidth ks → ps.length = ks.length + 1 →
    ks ≠ [] → ks.length ≤ 131071 →
    let split := splitBranch c ks.length ks.flatten.length
    let i := Nat.div ks.length 2
    (¬ split → BranchGrant c ps ks) ∧ (split →
      BranchGrant c (ps.take (i + 1)) (ks.take i) ∧
      BranchGrant c (ps.drop (i + 1)) (ks.drop (i + 1)))

def BranchSplice : Prop :=
  ∀ c (xs : List Splice.Arm), c.pageSize < 4294967296 →
    Keys (xs.dropLast.map Splice.Arm.key) → childrenValid (xs.map Splice.Arm.p) →
    Width c.keyWidth (xs.dropLast.map Splice.Arm.key) → 2 ≤ xs.length →
    ∀ ys, ys ∈ Splice.repairTail (Splice.branches c [] xs) →
      BranchGrant c (ys.map Splice.Arm.p) (ys.dropLast.map Splice.Arm.key)

-- Two separators can fill a 4 GiB allocation exactly. The second end
-- cannot be represented, and should_split requires at least three keys.
-- This is a witness about lengths, independent of tree reachability.
def EndBoundary : Prop :=
  let c : Config := ⟨4096, none, none, fun _ _ => False⟩
  let p : Page := ⟨0, 0, 20⟩
  let k := 2147483604
  let request := branchSize 2 (k + k) false
  p.valid ∧ k ≤ fieldLimit ∧ ¬ splitBranch c 2 (k + k) ∧
    request = extent c p ∧ ¬ request < 4294967296 ∧
    branchSize 2 (k + (k - 1)) false < 4294967296

end PageLog
