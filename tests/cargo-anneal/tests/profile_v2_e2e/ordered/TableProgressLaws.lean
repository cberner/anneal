-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ProgressSpec
import ProgressEdit
import FaultRoute
import ParkClient
import ParkRelease
import ParkClose
import RetainFinish
import FilterClient
import FlushStored
import MultiGroupLaws
import BatchProgress
import WalkProgressLaws
import TableApiRange
import PackingCheckVerify

namespace TableProgress
open Spec TreeFlow

private theorem ranges : Ranges := by
  intro f c cmp types order s allow h root w valid a b lower upper ds xs
  have walk := (WalkProgress.law w order (Scan.pointRouting f order)).2.2.2
  obtain ⟨v, rs, _, start, run, answers, budget, reliable, _⟩ :=
    walk h root valid a b lower upper ds
  exact ⟨v, rs, start, TableApi.wrapSteps types run, answers, budget, reliable⟩

private theorem batches : SpliceRun.Progress.Law := by
  have level := Level.law PageLog.law PageLog.branchSplice SpliceBranches.law
  have replace := Packing.replacement PageLog.law PageLog.leafPlan SpliceLeaves.law
  exact SpliceRun.Progress.law PageLog.law level Packing.greedy replace

theorem law (runs : Update.Native) : Law :=
  ⟨WalkProgress.law, ranges, batches, ⟨validation, edits runs, Fault.law⟩,
    Park.extraction, Park.released, Park.progress, Keep.law, Filter.law,
    Flush.law batches, Multi.law⟩

end TableProgress
