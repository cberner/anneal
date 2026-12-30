-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TagRunClient
import ReplayDeviceProof

namespace MVCC.TagRun

theorem driven {M : Type} (d : MirEval.Device M) (b : MirView.Body) (n pc x vs) :
    drive d b n pc x vs = (MirEval.run d b n pc x).map
      fun r => (vs.reverse ++ r.1, r.2) := by
  induction n generalizing pc x vs with
  | zero => cases pc <;> simp [drive, MirEval.run]
  | succ n ih =>
    cases pc with
    | none => simp [drive, MirEval.run]
    | some i =>
      rw [drive, MirEval.run]
      cases MirEval.tick d b i x with
      | none => rfl
      | some t =>
        cases h : MirEval.run d b n t.target t.state <;> simp [ih, h]

theorem checked (b a n) :
    check b a n = (run b a n).map fun r => (ControllerPath.decisions r.1, report r.2.data) := by
  simp [check, driven, run]

theorem law : Law := by
  intro b name p matches' a n ds r ok
  rw [checked] at ok
  cases ran : run b a n with
  | none => rw [ran] at ok; cases ok
  | some pair =>
    obtain ⟨vs, s⟩ := pair
    rw [ran, Option.map_some] at ok
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    have cert := ReplayDevice.law _ _ _ matches' _ _ (device a) State.sites
      contact (start a) n vs s ran
    have adm : TypedPath.Admitted b (input a vs s) :=
      ⟨ReplayDevice.model, rfl, (MirEval.sound ran).1⟩
    obtain ⟨t, raw⟩ := (TypedPath.law _ _ _ matches' _ _ adm).1
    refine ⟨⟨t, vs, s, ⟨raw, cert.raw, cert.unique, cert.frame⟩, rfl⟩, ?_, ?_⟩
    · intro call
      constructor
      · intro used
        exact ⟨vs, s, ⟨cert.checked _ used, cert.raw, cert.unique, cert.frame⟩, rfl⟩
      · rintro ⟨ws, z, obs, _⟩
        obtain ⟨rfl, _⟩ := cert.unique _ _ obs.raw
        exact obs.checked.used
    · rintro call _ ⟨ws, z, obs, rfl⟩
      exact congrArg report (cert.unique _ _ obs.raw).2

theorem proved {c : Case} {name : String} (link : MirView.Matches c.body name c.projection)
    (checked : c.passes) : c.Proven :=
  TagRun.law _ _ _ link _ 112 _ _ checked

end MVCC.TagRun
