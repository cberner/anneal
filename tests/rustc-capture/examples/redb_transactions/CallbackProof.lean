-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CallbackClient
import UnpersistedProof
import SweepTraceProof
import TableCodeProof
import AllocatorCallsProof

namespace MVCC.Callbacks
open Reclaim

theorem loop : Loop := ⟨rfl, rfl, rfl, rfl⟩

theorem retained (f : Family) (hit : Bool) : keep f hit = some (!hit) := by
  cases f <;> cases hit <;> rfl

theorem single (f : Family) (s : Unpersisted.State) (p : Nat) :
    call .deferred f s p =
      some (!(s.pages p), if s.pages p then Unpersisted.erase s p else s) := by
  rw [call, Unpersisted.result, Option.bind_some]
  dsimp only
  rw [retained]
  rfl

theorem run (m : Durability) (f : Family) (s : Unpersisted.State)
    (ps : List Nat) (once : ps.Nodup) :
    ∃ r, row m f s ps = some r ∧ Cleared m s ps r := by
  induction ps generalizing s with
  | nil =>
    exact ⟨⟨[], [], s⟩, rfl, rfl, rfl, fun _ _ => rfl,
      (fun _ _ h => by cases h), fun _ _ _ h => h⟩
  | cons p ps ih =>
    let ⟨away, rest⟩ := List.nodup_cons.mp once
    cases m with
    | immediate =>
      let ⟨r, done, freed, kept, other, _⟩ := ih s rest
      have now : call .immediate f s p = some (false, s) := rfl
      refine ⟨{ r with freed := p :: r.freed }, ?_, ?_, ?_, ?_,
        (fun h => by cases h), fun h => by cases h⟩
      · rw [row, now, Option.bind_some]
        dsimp only
        rw [done]
        rfl
      · rw [List.filter_cons, ← freed]; rfl
      · rw [List.filter_cons, ← kept]; rfl
      · exact fun q ne => other q (fun h => ne (.tail _ h))
    | deferred =>
      cases hit : s.pages p with
      | false =>
        let ⟨r, done, freed, kept, other, gone, matchSet⟩ := ih s rest
        refine ⟨{ r with kept := p :: r.kept }, ?_, ?_, ?_, ?_, ?_, matchSet⟩
        · rw [row, single, hit]
          change (row .deferred f s ps).map _ = _
          rw [done]; rfl
        · rw [List.filter_cons, ← freed]
          rw [show test .deferred s p = false from hit]; rfl
        · rw [List.filter_cons, ← kept]
          rw [show test .deferred s p = false from hit]; rfl
        · exact fun q ne => other q (fun h => ne (.tail _ h))
        · intro _ q member
          cases List.mem_cons.mp member with
          | inl eq => subst q; exact (other p away).trans hit
          | inr mem => exact gone rfl q mem
      | true =>
        let t := Unpersisted.erase s p
        let ⟨r, done, freed, kept, other, gone, matchSet⟩ := ih t rest
        have stable (q : Nat) (mem : q ∈ ps) :
            test .deferred t q = test .deferred s q :=
          Unpersisted.away s (fun eq => away (eq ▸ mem))
        have filter := List.filter_congr stable
        have retainedPs := List.filter_congr
          (fun q mem => congrArg Bool.not (stable q mem))
        refine ⟨{ r with freed := p :: r.freed }, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [row, single, hit]
          change (row .deferred f t ps).map _ = _
          rw [done]; rfl
        · rw [List.filter_cons, ← filter, ← freed]
          rw [show test .deferred s p = true from hit]; rfl
        · rw [List.filter_cons, ← retainedPs, ← kept]
          rw [show test .deferred s p = true from hit]; rfl
        · intro q ne
          exact (other q (fun h => ne (.tail _ h))).trans
            (Unpersisted.away s (fun eq => ne (List.mem_cons.mpr (.inl eq))))
        · intro _ q member
          cases List.mem_cons.mp member with
          | inl eq => subst q; exact (other p away).trans (Unpersisted.same _ _)
          | inr mem => exact gone rfl q mem
        · exact fun _ _ _ h => matchSet rfl _ _ (h.forget p)

open Isolation.Driver.Loops in
theorem emitted (m : Durability) (f : Family) (s : Unpersisted.State)
    (info : Tracking) (ps : List Nat) :
    drain m f (test m s) info ps = some (ps.filter (test m s)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have eq : freed m f (test m s p) (info p).1 (info p).2 = some (test m s p) := by
      rw [released]; cases m <;> rfl
    rw [drain, eq, ih, List.filter_cons]
    cases test m s p <;> rfl

theorem law : Law := by
  refine ⟨AllocatorCalls.callbacks, loop, ?_⟩
  intro m f s ps once
  let ⟨r, done, ok⟩ := run m f s ps once
  exact ⟨r, done, ok, fun _ _ => TableCode.complete _ _,
    (emitted m f s _ ps).trans (congrArg some ok.1.symm)⟩

end MVCC.Callbacks
