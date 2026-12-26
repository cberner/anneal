-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TreeCheckSpec
import PackingCheckVerify
import SeparatorExit
import DeleteRoot
import WordOrder
import TreeReplace
import TreeGuard

namespace TreeCheck
open Spec TreeEdit TreeFlow Trusted.MirSemantics Captured

-- Use the bound proved for the borrowed result of the byte method.
-- At fixed width branch_separator always returns the left key.
theorem bytes (c : Config) :
    Separates (byteKeys { c with keyWidth := none }) (byteSeparator none) := by
  intro a b lt
  let ⟨low, high, short, _⟩ := Separator.routes lt
  exact ⟨low, high, short, fun fixed => by cases fixed⟩

theorem preserve {c : Config} {cmp : Compare} (order : KeyOrder c cmp)
    {pick : Spec.Separator} (sep : Separates c pick) : Preserve c pick := by
  let ⟨_, _, _, _, pages, _, limits, _, _, _, _, bounds, _⟩ := PackingCheck.production
  have paths := Route.paths pages PageLog.deleteLaw PageLog.leafPlan
    BuilderSplit.leaf PageLog.branchPlan BuilderSplit.branch
    SpliceLeaves.law SpliceBranches.law PageLog.branchSplice
  let ⟨_, cut, _, _, _, _, leaf, _, pack, lift, repair, driver, _, _, _, _,
    _, _, _, arrival, removal, _⟩ := paths
  have tip := Cascade.leafLaw pages leaf pack
  have put := Cascade.pathLaw pages tip (Cascade.layerLaw lift)
  have erase := RemovePath.pathLaw pages (RemovePath.leafLaw cut PageLog.deleteLaw)
    (RemovePath.actionLaw pages repair)
  exact ⟨start arrival.1 order, miss driver order,
    TreeEdit.insert limits tip put arrival.2 order sep,
    TreeEdit.delete PageLog.deleteLaw limits bounds erase removal order sep⟩

theorem production : Production :=
  ⟨PackingCheck.production, Separator.law, fun _ _ order _ sep => preserve order sep,
    fun c => ⟨preserve (WordOrder.total c) (MapProof.separator_law.2.1 c),
      preserve (ByteKeys.total _) (bytes c)⟩⟩

theorem examples : Example.Promoted ∧ Example.Redirected ∧ Guard.Guarded :=
  ⟨Example.promote production, Example.redirect production, Guard.guarded production⟩

theorem verify : UnitTheoremV2 ⟨program, specs⟩ := by
  let ⟨scope, width, profile, present, entry, unique, safe, size, ctor, reader, _⟩ :=
    PackingCheck.verify
  exact ⟨scope, width, profile, present, entry, unique, safe, size, ctor,
    reader, production⟩

end TreeCheck
