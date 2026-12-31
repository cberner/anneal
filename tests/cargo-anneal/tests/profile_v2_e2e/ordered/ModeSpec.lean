-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Trusted.Framework.Instances
import ByteMir
import BranchMir
import BuildMir
import EditMir
import EraseMir
import FillMir
import FlowMir
import GateMir
import LeafMir
import PlanMir
import RawMir
import ReadMir
import SplitMir
import GetMir
import PublicMir
import InsertRunMir
import WriteMir
import RangeMir
import MoveMir

namespace Ordered
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework

-- The supplementary Tree Borrows proofs use unwatchedRuns. Check
-- that this agrees with the framework for every entry and claim.
-- Adding a raw pointer anywhere in a captured program can
-- change the choice even for a reader that never uses that body.
def Agrees (p : Program) :=
  ∀ (entry : Nat) (claim : RunWatch → Prop),
    (ofRunsTb { p with entryDefId := entry } claim ↔ claim unwatchedRuns) ∧
    ∀ q step, wellFormedRunsTb { p with entryDefId := entry } q claim step ↔
      claim unwatchedRuns

-- Include every inherited Tree Borrows program in the receipt,
-- particularly the separator used by both point and range readers.
def PageModes :=
  Agrees ByteMir.program ∧ Agrees BranchMir.program ∧
  Agrees BuildMir.program ∧ Agrees EditMir.program ∧
  Agrees EraseMir.program ∧ Agrees FillMir.program ∧
  Agrees FlowMir.program ∧ Agrees GateMir.program ∧
  Agrees LeafMir.program ∧ Agrees PlanMir.program ∧
  Agrees RawMir.program ∧ Agrees ReadMir.program ∧ Agrees SplitMir.program

def RunModes :=
  Agrees GetMir.program ∧ Agrees WriteMir.program ∧
  Agrees RangeMir.program ∧ Agrees MoveMir.program ∧
  Agrees PublicMir.program ∧ Agrees InsertRunMir.program ∧ PageModes

end Ordered
