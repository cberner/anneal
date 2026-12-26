-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SpliceRiseSpec
import TreeEffect
import LevelLive

namespace TreeFlow.SpliceRun
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow
open Splice (Arm)
open Packing (Supply)
open Repack (Compact)

variable {c : Config} {d : Directory} {s : Store} {p : Page} {node : Node}
  {xs : List Arm} {i : Nat} {gs : Supply} {rs ts : List Request}

theorem finalApp (d : Directory) (rs ts : List Request) :
    final d (rs ++ ts) = final (final d rs) ts := by
  induction rs generalizing d with
  | nil => rfl
  | cons r rs ih => exact ih _

theorem combine (a : Prepared c d rs) (b : Prepared c (final d rs) ts) :
    Prepared c d (rs ++ ts) := by
  induction rs generalizing d with
  | nil => exact b
  | cons r rs ih => exact ⟨a.1, ih a.2 b⟩

theorem untouched (first : Untouched rs p) (last : Untouched ts p) :
    Untouched (rs ++ ts) p := by
  intro r m
  exact (List.mem_append.mp m).elim (first r) (last r)

theorem preserved (same : Untouched rs p) : final d rs p = d p := by
  induction rs generalizing d with
  | nil => rfl
  | cons r rs ih =>
    have later : Untouched rs p := fun _ m => same _ (.tail _ m)
    exact (ih later).trans (away _ _ (same _ (.head _)))

theorem next (ok : Verified c d s rs) : ∃ db, Step c d s rs db := by
  obtain ⟨db, ran, base, free, _⟩ := ok.2.2
  exact ⟨db, ok, ran, base, free⟩

theorem unchanged {db : Store} (step : Step c d s rs db) (same : Untouched rs p) :
    db p = s p ∧ final d rs p = d p := by
  obtain ⟨out, ran, _, _, _, kept⟩ := step.1.2.2
  have eq := Option.some.inj (step.2.1.symm.trans ran)
  exact eq.symm ▸ kept p same

theorem freshSteps {d : Directory} {groups : List (List Arm)}
    (here : d p = some node) (grants : Level.Grants c gs d i groups) :
    Untouched (Level.writes gs i groups) p := by
  induction groups generalizing i d with
  | nil => exact fun _ m => nomatch m
  | cons xs more ih =>
    have ne := different grants.1.1 here
    intro r m
    rw [Level.writes] at m
    cases m with
    | head => exact ne
    | tail _ h => exact ih ((away _ _ ne).trans here) grants.2.2 r h

theorem freshLeaves {groups : List (List Entry)}
    (here : d p = some node) (grants : Packing.Grants c gs d i groups) :
    Untouched (Packing.writes gs i groups) p := by
  induction groups generalizing i d with
  | nil => exact fun _ m => nomatch m
  | cons xs more ih =>
    have ne := different grants.1.1.1 here
    intro r m
    rw [Packing.writes] at m
    cases m with
    | head => exact ne
    | tail _ h => exact ih ((away _ _ ne).trans here) grants.2 r h

end TreeFlow.SpliceRun
