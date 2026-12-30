-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RegionBits
import TakePlanClient
import BitmapSearchProof

namespace MVCC.RegionScan.Client
open BitmapOps BitmapSearch
open BitmapPool.Client (full)
open TakePlan.Client (small flat)

def zero : Plane := fun _ _ => true
def noHint : Plan := ⟨zero, [], []⟩
def single (i : Nat) : Plane := BitmapOps.put full ⟨0, i, 0⟩ false 0 0

theorem bit (i x : Nat) : atBit (single i) x = false ↔ x = i := by
  refine ⟨fun openBit => ?_, fun eq => eq.symm ▸ BitmapOps.same full ⟨0, i, 0⟩ false⟩
  by_cases eq : x = i
  · exact eq
  have different : atBit (single i) x = true :=
    BitmapOps.different full ⟨0, i, 0⟩ ⟨0, x, 0⟩ false
      (fun h => eq (congrArg M1.Page.index h))
  rw [different] at openBit
  cases openBit

theorem exhausted (d : Nat) : Ready full d none noHint :=
  ⟨fun _ _ _ _ _ => rfl, .done (fun _ h => by cases h) rfl⟩

theorem only {a : Grid} {d z : Nat} (size : z < 64)
    (rest : ∀ i, i ≠ z → TakePlan.Full a i d) :
    Ready a d (some z) ⟨single z, [], []⟩ := by
  have packed : Packed (single z) [] :=
    fun i hit => by rw [(bit z i).mp hit]; exact size
  refine ⟨fun i busy => rest i (fun eq => ?_), .done packed ?_⟩
  · have conflict := (bit z i).mpr eq
    rw [busy] at conflict
    cases conflict
  apply ((BitmapSearch.law _ _ packed).2.2.2.2 z).mpr
  exact ⟨(bit z z).mpr rfl, fun x found => Nat.le_of_eq ((bit z x).mp found).symm⟩

def stale : Probe := ⟨⟨3, ⟨1, 1, 0⟩, flat⟩, []⟩

-- Region three is reported available even though its only page
-- is busy. One failed alloc_inner and mark_full exhaust the hints.
theorem retry : Ready full 0 none ⟨single 3, [stale], []⟩ := by
  have first : Packed (single 3) [] :=
    fun i hit => by rw [(bit 3 i).mp hit]; decide
  have noMore (i : Nat) : atBit (mark (single 3) 3) i ≠ false := by
    intro hit
    obtain ⟨ne, before⟩ := (marked _ _ _).mp hit
    exact ne ((bit _ _).mp before)
  have last : Packed (mark (single 3) 3) [] := fun i hit => (noMore i hit).elim
  have empty := (BitmapSearch.law _ _ last).2.2.2.1.mpr
    (fun i => busy (noMore i))
  have none : TakePlan.Input ⟨1, 1, 0⟩ full 3 flat :=
    small (by decide) (by decide) (fun _ _ h => by cases h)
  exact ⟨fun _ _ _ _ _ => rfl, .retry first rfl ⟨none, rfl⟩ (.done last empty)⟩

theorem again (law : Law) (last) :
    ¬ Ready full 0 none ⟨single 3, [stale, stale], last⟩ := by
  intro checked
  have twice : List.Pairwise (· < ·) [3, 3] := (law _ _ _ _ checked).increasing
  exact Nat.lt_irrefl 3 ((List.pairwise_cons.mp twice).1 3 (by decide))

end MVCC.RegionScan.Client
