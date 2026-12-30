-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RegionScanClient
import TakePlanProof

namespace MVCC.RegionScan
open BitmapOps BitmapSearch TakePlan

variable {a : Grid} {bits : Plane} {d : Nat} {hit : Option Nat} {ts : List Probe}
  {last : List Plane}

theorem next {z} (ok : Optimistic a d bits) (full : Full a z d) :
    Optimistic a d (mark bits z) := by
  intro x set
  by_cases same : x = z
  · subst x
    exact full
  apply ok
  apply busy
  intro old
  have clear := (marked bits z x).mpr ⟨same, old⟩
  rw [set] at clear
  cases clear

theorem done (ok : Optimistic a d bits) (packed : Packed bits last)
    (found : search bits last = hit) : Checked a d hit bits [] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases hit with
    | none => exact fun _ h => by cases h
    | some z =>
      intro x visited
      have eq : x = z := List.mem_singleton.mp visited
      subst x
      exact (((BitmapSearch.law _ _ packed).2.2.2.2 z).mp found).1
  · cases hit <;> simp only [regions, misses, List.map_nil, List.nil_append,
      Option.toList, List.pairwise_cons, List.not_mem_nil, false_implies,
      implies_true, List.Pairwise.nil, and_self]
  · exact fun _ h => by cases h
  · cases hit with
    | none => exact fun z => ok z ((BitmapSearch.law _ _ packed).2.2.2.1.mp found z)
    | some z =>
      intro x lt
      have first := (((BitmapSearch.law _ _ packed).2.2.2.2 z).mp found).2
      exact ok x (busy (fun free => Nat.not_le_of_lt lt (first x free)))

theorem valid (scan : Scan a d hit last bits ts) (ok : Optimistic a d bits) :
    Checked a d hit bits ts := by
  induction scan with
  | done packed found => exact done ok packed found
  | @retry bits levels m rest packed found miss _ ih =>
    have full := (TakePlan.law _ _ _ _ _ miss.1).2.1.exhausted.mp miss.2
    have more := ih (next ok full)
    obtain ⟨free, first⟩ := ((BitmapSearch.law _ _ packed).2.2.2.2 _).mp found
    have later (z) (visit : z ∈ regions rest hit) :=
      (marked _ _ _).mp (more.visited z visit)
    refine ⟨?_, ?_, ?_, more.excluded⟩
    · intro z h
      rcases List.mem_cons.mp h with eq | visit
      · exact eq ▸ free
      · exact (later z visit).2
    · apply List.pairwise_cons.mpr
      refine ⟨?_, more.increasing⟩
      intro z visit
      exact Nat.lt_of_le_of_ne (first _ (later z visit).2) (Ne.symm (later z visit).1)
    · intro t h
      rcases List.mem_cons.mp h with eq | visit
      · subst t
        exact ⟨miss, full⟩
      · exact more.rejected t visit

theorem law : Law := fun _ _ _ _ run => valid run.2 run.1

end MVCC.RegionScan
