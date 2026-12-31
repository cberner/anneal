-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ProgressEditSpec
import FaultRouteSpec
import ParkClientSpec
import ParkChainSpec
import ParkCloseSpec
import RetainFinishSpec
import FilterClientSpec
import FlushStoredSpec
import MultiGroupSpec
import WalkProgressSpec
import BatchProgressSpec
import TableApiSpec

namespace TableProgress
open Spec

-- A finite client can stop immediately, alternate ends or keep asking
-- after a failure. Charge only delivered rows against the range. Unlike
-- an iterator, a cursor does not promise exhaustion under reversal.
def Ranges := ∀ f c cmp, Point.Types f c → KeyOrder c cmp → ∀ s allow h root,
  let w : Scan.World := ⟨c, s, cmp, Scan.probes f c cmp, allow⟩
  Scan.Snapshot w h root → ∀ a b, Scan.Legal c a → Scan.Legal c b → ∀ ds : List Scan.Side,
    let xs := Scan.selectedRows cmp a b root
    ∃ v rs, Scan.Starts w root a b v ∧ TableApi.PublicSteps f w v (.live []) ds rs ∧
      Scan.Answers xs ds rs ∧ WalkProgress.Budget w xs.length ds.length rs ∧
      (Scan.Reliable w → rs = Scan.normal xs ds)

-- Each public edit checks its argument domain before the first page
-- request. Expose the resource and failure cases under one claim.
def Mutations := Validation ∧ Edits ∧ Fault.Law

-- The rank for a push is the remaining tree height, for a return the
-- unvisited frames. The crown of a batch is charged to the number of
-- live nodes, not the height of the old tree. No input trace or fuel
-- is required for any of these controllers.
structure Law : Prop where
  walks : WalkProgress.Law
  ranges : Ranges
  batches : TreeFlow.SpliceRun.Progress.Law
  changes : Mutations
  consumer : Park.Extraction
  release : Park.Released
  park : Park.Progress
  retain : Keep.Law
  extract : Filter.Law
  flush : Flush.Law
  groups : Multi.Law

end TableProgress
