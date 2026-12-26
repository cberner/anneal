-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SpliceCommit
import LeafReplacement

namespace TreeFlow.SpliceRun
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow
open Splice (Arm)
open Packing (Supply)
open Repack (Compact)

variable {c : Config} {d : Directory} {s : Store} {xs ys : List Arm} {x : Arm}
  {n i : Nat} {gs : Supply} {count : Nat} {k : Option Bytes} {b : Batch}
  {sep : Packing.Separator}

theorem indexed {groups : List (List Entry)}
    (ok : Packing.Sized groups) (enc : Encoder c sep)
    (keys : ∀ x, x ∈ groups.flatten → Key c x.1)
    (grant : Packing.Grants c gs d i groups) :
    Level.Sound c ((Packing.stamps sep gs i groups).map stem) := by
  induction groups generalizing d i with
  | nil => exact fun _ h => nomatch h
  | cons xs more ih =>
    have ne := (ok _ (.head _)).1
    have last : Packing.lastOf xs ∈ xs := by
      unfold Packing.lastOf
      rw [List.getLast?_eq_some_getLast ne]
      exact List.getLast_mem ne
    rw [List.flatten_cons] at keys
    have good := keys _ (List.mem_append.mpr (.inl last))
    have tag : Key c (Packing.bound sep (Packing.lastOf xs) more.flatten) := by
      cases h : more.flatten with
      | nil => exact good
      | cons y ys =>
        rw [h] at keys
        exact enc _ _ good (keys y (List.mem_append.mpr (.inr (.head _))))
    intro x m
    rw [Packing.stamps, List.map_cons] at m
    cases m with
    | head =>
      refine ⟨grant.1.1.2.valid, ?_⟩
      intro k eq
      exact Option.some.inj eq ▸ tag
    | tail _ after =>
      exact ih (fun _ m => ok _ (.tail _ m))
        (fun _ m => keys _ (List.mem_append.mpr (.inr m))) grant.2 _ after

theorem compact (packing : Packing.ReplacementLaw) (h : b.Inputs d s)
    (grant : Packing.Grants b.c b.first d 0 b.plan) :
    Packing.Replacement b.c b.entries b.first b.sep ∧ Compact b.c b.made ∧
    Verified b.c d s b.requests := by
  let ⟨flat, sized, make⟩ := packing b.c b.entries h.sizes
  let ⟨call, length, write⟩ := make b.first b.sep
  have eq : b.plan.flatten = b.entries := flat
  have count := Packing.countLimit _ (fun _ m => (sized _ m).1)
  rw [flat] at count
  have n : b.made.length = b.plan.length := by
    unfold Batch.made
    rw [List.length_map]
    exact length
  have small : b.made.length < 2^62 := by
    rw [n]; exact Nat.lt_of_le_of_lt count h.small
  have sound : Level.Sound b.c b.made := indexed sized h.encoder
    (fun _ m => h.legal _ (eq ▸ m)) grant
  refine ⟨call, ⟨⟨?_, Nat.lt_trans small (by decide), sound, ?_⟩, small⟩,
    write d s h.supported h.free h.base grant⟩
  · apply List.length_pos_iff.mp
    rw [n]
    exact List.length_pos_iff.mpr fun nil =>
      h.live (eq.symm.trans (congrArg List.flatten nil))
  · apply Level.complete
    intro x m
    obtain ⟨y, _, rfl⟩ := Level.origin m
    rfl

end TreeFlow.SpliceRun
