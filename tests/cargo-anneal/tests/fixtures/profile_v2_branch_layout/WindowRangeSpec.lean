-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WindowBuildSpec

namespace TreeFlow.Window
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow BuilderBudget
open Splice (Arm)
open SpliceRun (stem)

def Retained (w : Work) (z : Band) :=
  z.Inside w.p ∧ z.rows.Sublist (w.contents z.lo z.width) ∧
    z.rows.length + w.removed = (w.contents z.lo z.width).length

def Sources (w : Work) :=
  ∀ i, i < w.p.n →
    Fields.LeafFields w.c (w.page i) (w.old i) ∧
      LeafEdit.count (w.page i) = (w.old i).length ∧
      LeafEdit.total w.c (w.page i) = leafSize w.c (w.old i)

def Bounded (w : Work) (z : Band) :=
  Retained w z ∧ z.rows.length ≤ 2^32 ∧ leafSize w.c z.rows < 2^64 ∧
    Packing.Inputs w.c z.rows ∧ ∀ x, x ∈ z.rows → Key w.c x.1

def Leaves (w : Work) (d : Directory) (s : Store) :=
  Packing.LeafPlan w.c w.selected.rows ∧
    Packing.Replacement w.c w.selected.rows w.grants w.sep ∧
    w.leaves.length ≤ w.selected.rows.length ∧ Verified w.c d s w.requests

def Output (w : Work) (d : Directory) :=
  w.p.Valid ∧ w.p.Reads ∧ Driver.indexed w.savedPath ∧
    (w.ids.length = w.selected.width ∧
      ∀ q, q ∈ w.ids → ∃ xs, d q = some (.leaf xs)) ∧
    w.nodes.length = w.selected.total w.p w.leaves ∧
    w.nodes.length ≤ 65536 + 2^32 ∧ Level.Sound w.c w.nodes ∧
    Level.Known w.nodes ∧ (parts w.nodes).size w.c < 2^64

end TreeFlow.Window
