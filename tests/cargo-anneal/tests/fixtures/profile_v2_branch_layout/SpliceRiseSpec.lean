-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RepackSpec

namespace TreeFlow.SpliceRun
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow
open Splice (Arm)
open Packing (Supply)
open Repack (Compact)

structure Stage where
  nodes : List Arm
  events : List Event
  writes : List Request

def Step (c : Config) (d : Directory) (s : Store) (rs : List Request) (db : Store) :=
  Verified c d s rs ∧ PageLog.execute c s rs = some db ∧
    Present c db (final d rs) ∧ Disjoint (final d rs)

abbrev Supplies := Nat → Supply

-- Each round of build_branch_nodes packs at least two children per
-- node. Use the initial child count as fuel and prove that one node
-- remains before indexing slot zero.
noncomputable def climb (c : Config) (place : Supplies) : Nat → List Arm → Stage
  | 0, xs => ⟨xs, [], []⟩
  | n+1, xs =>
    if 1 < xs.length then
      let next := Level.parents c xs (place n)
      let t := climb c place n next
      ⟨t.nodes, Repack.packNodes c xs next :: t.events,
       Level.changes c xs (place n) ++ t.writes⟩
    else ⟨xs, [], []⟩

def Space (c : Config) (place : Supplies) : Nat → List Arm → Directory → Prop
  | 0, _, _ => True
  | n+1, xs, d =>
    1 < xs.length →
      Level.Grants c (place n) d 0 (Level.batches c xs) ∧
      Space c place n (Level.parents c xs (place n))
        (final d (Level.changes c xs (place n)))

def Levels (c : Config) (place : Supplies) : Nat → List Arm → Prop
  | 0, _ => True
  | n+1, xs =>
    1 < xs.length → Level.Inputs c xs ∧ Level.Build c xs (place n) ∧
      Levels c place n (Level.parents c xs (place n))

def Rise : Prop :=
  ∀ c d s place n xs, Supported c → Disjoint d → Present c s d →
    Level.Live c xs → xs.length ≤ n → Space c place n xs d →
    let t := climb c place n xs
    Levels c place n xs ∧
    (∃ x, t.nodes = [x] ∧ x.p.valid) ∧
    Verified c d s t.writes ∧
    ∀ p node, d p = some node → Untouched t.writes p

end TreeFlow.SpliceRun
