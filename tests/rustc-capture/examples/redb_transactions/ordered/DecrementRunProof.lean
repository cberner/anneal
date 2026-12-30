-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DecrementRunClient
import ReaderFramesProof
import ReplayDeviceProof

namespace MVCC.DecrementRun
open MirEvidenceTxReadMir TypedCalls ReaderFrames

theorem offset (n a e b) (step : ReadCode.effect a e = some b) :
    ReadCode.effect (n + a) e = some (n + b) := by
  unfold ReadCode.effect at step ⊢
  cases h : ReadCode.change e <;> rw [h] at step
  · cases step
    rfl
  · cases a <;> cases step
    rfl
  · cases step
    rfl

theorem observed {n t} (used : Uses body_decrement (releasePath n) t) :
    Seen n t ∧ Completed t ReadCode.effect (n + 1) n := by
  have proof := Client.runCount n
  cases run : execute n with
  | none => rw [run] at proof; cases proof
  | some pair =>
    rcases pair with ⟨vs, s⟩
    rw [run, Option.map_some] at proof
    simp only [Option.some.injEq, Prod.mk.injEq] at proof
    obtain ⟨choices, remaining, saved, entry, removed⟩ := proof
    have cert := ReplayDevice.law _ _ _ Links.law.allTxReadMir.link_decrement _ _
      device departing ReadCode.effect (initialState n) 7 vs s run
    have checked := cert.checked t ⟨used.1, used.2.trans choices.symm⟩
    have frame := ReplayDevice.mapFrame (n + ·) (offset n) cert.frame
    refine ⟨⟨vs, s, checked, cert.raw, cert.unique, choices, frame, saved, entry, removed⟩,
      completed ?_⟩
    have step := MirView.fold_eq frame checked.raw.applied [.returned (t.state 0)]
    change MirView.fold ReadCode.effect (n + 1) t.events = some (n + departing s.data) at step
    rw [remaining] at step
    exact step

theorem law : Law := by
  constructor
  · intro n
    refine ⟨(ReaderFrames.law.2.2.2.1 n 0).2.2.2.1, ?_⟩
    intro t
    refine ⟨observed, ?_⟩
    rintro ⟨⟨_, _, seen⟩, _⟩
    exact ⟨seen.checked.used.1, seen.checked.used.2.trans seen.choices⟩
  · rintro entry bad ⟨vs, y, r⟩
    have impossible := MirEval.computed r (Nat.le_add_right vs.length 3)
    rw [Client.refused entry bad] at impossible
    cases impossible

end MVCC.DecrementRun
