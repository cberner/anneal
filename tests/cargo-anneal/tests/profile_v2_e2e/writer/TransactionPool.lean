-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TransactionDirectory
import TransactionInsert

namespace TransactionPool
open MVCC MVCC.PublicMap MVCC.TableBytes MVCC.BitmapOps
open BitmapPool.Client (full)
open TransactionInsert (file grew allocated)
open TakePlan.Client (small flat)

def directory := number TransactionDirectory.page
def pair := Pages.page directory
def one := Pages.page 1
def pool : Pool := [pair, one]
def bits := BitmapOps.put (grew 1) pair false
def layout : MergePlan.Region := ⟨4, 4, 2⟩
def hints : RegionScan.Plan := ⟨RegionScan.Client.single 0, [], []⟩

theorem busy : BitmapPool.Lists full [] :=
  fun _ => ⟨(fun h => by cases h), fun h => by cases h⟩

theorem start : Start file pool bits := by
  refine ⟨by decide, .cons ?_ (.cons (fun _ h => by cases h) .nil), (busy.clear _).clear _⟩
  intro q h
  have eq : q = one := List.mem_singleton.mp h
  subst q
  exact .inr (.inr (by decide))

theorem openRegion {a : Grid} {xs : Pool} (listed : BitmapPool.Lists a xs)
    (inside : ∀ p ∈ xs, p.region = 0 ∧ MergePlan.Fits layout p) (order : Nat) :
    RegionScan.Ready a order (some 0) hints ∧ TakePlan.Input layout a 0 flat := by
  constructor
  · apply RegionScan.Client.only (by decide)
    intro z diff d _ i
    apply RegionScan.busy
    intro openBit
    exact diff (inside _ ((listed ⟨z, i, d⟩).mp openBit)).1
  · apply small (by decide) (by decide)
    intro q _ free
    exact (inside _ ((listed q).mp free)).2

-- Claiming the pair leaves the singleton free. Compare every
-- bitmap word, including the other order at the same index.
theorem reserved : BitmapOps.put bits pair true = grew 1 := by
  funext r d q i
  by_cases eq : r = pair.region ∧ d = pair.order ∧ q = pair.index / 64
  · obtain ⟨rfl, rfl, rfl⟩ := eq
    change BitmapOps.edit (BitmapOps.edit (fun _ => true) 1 false) 1 true i = true
    unfold BitmapOps.edit
    cases decide (i = 1) <;> rfl
  · simp only [bits, BitmapOps.put, ite_eq_right eq]

theorem readyDirectory (s : Store) :
    GrantFrames.Ready s bits false false directory (grew 1) [one] := by
  obtain ⟨scan, ok⟩ := openRegion start.2.2 (by
    intro p h
    rcases List.mem_cons.mp h with eq | tail
    · subst p; exact ⟨rfl, by unfold MergePlan.Fits; decide⟩
    · cases List.mem_singleton.mp tail
      exact ⟨rfl, by unfold MergePlan.Fits; decide⟩) 1
  refine ⟨(fun h => by cases h), bits, hints, .same, layout, scan, ?_,
    busy.clear _, .cons (fun _ h => by cases h) .nil⟩
  rw [← reserved]
  exact .normal (d := 1) (i := 1) ok rfl

theorem readyRow (s : Store) :
    GrantFrames.Ready s (grew 1) false false 1 (allocated 1) [] := by
  have listed : BitmapPool.Lists (grew 1) [one] := busy.clear _
  obtain ⟨scan, ok⟩ := openRegion listed (by
    intro p h
    cases List.mem_singleton.mp h
    exact ⟨rfl, by unfold MergePlan.Fits; decide⟩) 0
  exact ⟨(fun h => by cases h), grew 1, hints, .same, layout, scan,
    .normal (d := 0) (i := 1) ok rfl, MemoryOps.Client.mark listed, .nil⟩

end TransactionPool
