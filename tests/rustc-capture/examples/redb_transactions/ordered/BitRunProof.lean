-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BitRunClient
import ReplayDeviceProof
import ReaderFramesProof
import CallRecords

namespace MVCC.BitRun
open MirEvidenceBuddyMir TypedCalls TakePlan BitmapOps

variable {a : Grid} {z d : Nat} {levels : Levels}

theorem consistent (a : Grid) (z d : Nat) (levels : Levels) (s e k)
    (step : monitor (probe a z d levels) s e = some k) :
    bit z d levels (display a z d levels s) e = some (display a z d levels k) := by
  unfold bit
  unfold monitor at step
  cases c : classify e with
  | mismatch => rw [c] at step; cases step
  | other =>
    simp only [c] at step
    cases step
    rfl
  | search =>
    simp only [c] at step
    split at step
    · rename_i eq
      subst s
      cases step
      rfl
    · cases step
  | mark =>
    simp only [c] at step
    split at step
    · rename_i ok
      obtain ⟨rfl, ok⟩ := ok
      cases step
      simp only [display]
      cases result : probe a z d levels with
      | none => rw [result] at ok; cases ok
      | some i => rfl
    · cases step

theorem observed {t} (used : Uses body_takeBit (path (probe a z d levels)) t) :
    Seen a z d levels t ∧
      ReaderFrames.Completed t (bit z d levels) (a, none) (output a z d (probe a z d levels)) := by
  let result := probe a z d levels
  have proof := Client.returned result
  cases run : Client.execute result with
  | none => rw [run] at proof; cases proof
  | some pair =>
    rcases pair with ⟨vs, s⟩
    rw [run, Option.map_some] at proof
    simp only [Option.some.injEq, Prod.mk.injEq] at proof
    obtain ⟨choices, reply, written, code⟩ := proof
    have cert := ReplayDevice.law _ _ _ Links.law.allBuddyMir.link_takeBit _ _
      (device result) phase (monitor result) begin 6 vs s run
    have checked := cert.checked t ⟨used.1, used.2.trans choices.symm⟩
    have frame := ReplayDevice.mapFrame (display a z d levels)
      (consistent a z d levels) cert.frame
    have final : display a z d levels (phase s.data) = output a z d result := by
      rw [code]
      unfold result
      cases returned : probe a z d levels with
      | none => exact congrArg (fun i => (a, i)) returned
      | some i => exact congrArg (output a z d) returned
    refine ⟨⟨vs, s, rfl, checked, cert.raw, cert.unique, choices, reply, written, frame, final⟩,
      ReaderFrames.completed ?_⟩
    have step := MirView.fold_eq frame checked.raw.applied [.returned (t.state 0)]
    change MirView.fold (bit z d levels) (a, none) t.events =
      some (display a z d levels (phase s.data)) at step
    exact step.trans (congrArg some final)

theorem law : Law := by
  intro a z d levels
  constructor
  · cases probe a z d levels with
    | none => exact (records Links.law.allBuddyMir.link_takeBit (ds := [1]) rfl).1
    | some i => exact (records Links.law.allBuddyMir.link_takeBit (ds := [0]) rfl).1
  · intro t
    refine ⟨observed, ?_⟩
    rintro ⟨⟨vs, s, seen⟩, _⟩
    exact ⟨seen.checked.used.1, seen.checked.used.2.trans seen.choices⟩

end MVCC.BitRun
