-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RouteSpec
import PlanDecide
import CutEffect
import RedirectEffect
import InPlacePath
import RootWrites
import LeafMiss
import BatchInsert
import LiftFit
import NearMerge
import SearchDriver
import CursorDriver
import GreedyPlan
import LeafReplacement
import LevelLive
import SpliceProofs
import WindowProofs
import CascadeProofs
import RemovePathProofs
import PruneProofs

namespace Route
open TreeFlow

theorem paths : Paths := by
  intro pages delete leaf split branch division leaves levels splice
  have cut := Cut.law pages delete
  have pack := Rebuild.packed pages leaf split
  have level := Level.law pages splice levels
  have replace := Packing.replacement pages leaf leaves
  have grow := Grow.law pages
  have driver := Driver.law pages cut
  have leafCall := LeafCall.law pages
  have rebuild := Rebuild.law pages pack
  have lift := Lift.law pages branch division
  have finish := Finish.law pages delete
  have repair := Repair.law pages delete pack (Lift.pack pages branch division)
  have cursor := Driver.cursor cut
  have window := Window.law pages Packing.greedy replace
  exact ⟨PlanDelete.law pages delete, cut, Redirect.law pages,
    InPlace.law pages, finish, grow,
    leafCall, pack, rebuild, lift,
    repair, driver, cursor, Packing.greedy,
    replace, level,
    Repack.law pages level, SpliceRun.law pages level Packing.greedy replace,
    window,
    Cascade.law pages grow driver leafCall rebuild lift,
    RemovePath.law pages delete cut repair finish driver cursor,
    Prune.law pages window replace repair finish⟩

end Route
