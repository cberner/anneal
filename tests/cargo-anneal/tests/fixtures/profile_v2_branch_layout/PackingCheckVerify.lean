-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Captured
import PackingCheckSpec
import HeaderLaws
import FillWindow
import FillCases
import DispositionProofs
import BuilderPlanProofs
import RouteCodeProofs
import FillInput
import RoutePaths
import DispatchCode

namespace PackingCheck
open FillBounds
open Trusted.MirSemantics Captured TreeFlow

theorem production : Production := by
  have paths := Route.paths PageLog.law PageLog.deleteLaw PageLog.leafPlan
    BuilderSplit.leaf PageLog.branchPlan BuilderSplit.branch
    SpliceLeaves.law SpliceBranches.law PageLog.branchSplice
  let ⟨plan, _, _, _, finish, _, _, packed, replace, lift, repair, _, _,
    greedy, batch, level, _, _, window, _⟩ := paths
  let ⟨_, _, _, inner, near⟩ := repair
  exact ⟨Dispatch.builders, Dispatch.Gate.code, RouteCode.law, Fill.law,
    PageLog.law, plan.1, runs, build_leaves packed replace,
    build_branches lift, leaf_batches greedy batch, branch_batches level,
    erase plan, siblings plan.2.1 near, windows window greedy,
    branch_siblings inner, roots finish⟩

theorem instances :
    Packing.LeafPlan (Sample.fixed 60) Sample.four ∧
    Packing.LeafPlan (Sample.fixed 64) Sample.four ∧
    Packing.LeafPlan Sample.bytes Sample.uneven ∧
    LeafDivision.Calls (Sample.fixed 64) Sample.four := by
  let ⟨_, _, _, _, _, _, _, _, _, batches, _⟩ := production
  exact Sample.instance_calls batches

theorem verify : UnitTheoremV2 ⟨program, specs⟩ := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · decide
  · intro i b h
    cases i with
    | zero => injection h with he; subst he; exact Header.constructor.safe
    | succ i => cases h
  · exact ⟨rfl, ⟨body_0, Header.constructor.1, rfl, fun q hv =>
      (Header.constructor.2.2 q hv).2⟩, Header.cached, production⟩

end PackingCheck
