-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TagImageClient
import DeviceImageProof
import TagRunProof

namespace MVCC.TagImage
open TagRun DeviceImage TypedCalls

theorem available (c : Case) (ok : c.passes) : ∃ i : Invocation Memory, Accepts i c := by
  unfold Case.passes at ok
  rw [checked] at ok
  cases h : run c.body c.request 112 with
  | none => rw [h] at ok; cases ok
  | some pair =>
    obtain ⟨vs, s⟩ := pair
    exact ⟨⟨input c.request vs s, tracked State⟩,
      DeviceImage.law.2 _ _ (device c.request) State.sites contact _ _ _ _ _ h⟩

variable {M : Type} {i : Invocation M} {c : Case} {name : String}

theorem bound (link : MirView.Matches c.body name c.projection) (valid : c.Proven)
    (ok : Accepts i c) {t} (seen : c.Seen t) : Bound i c t := by
  have observed := image ok
  have used := (valid.2.1 t).mpr seen
  obtain ⟨vs, s, same, expected⟩ := seen
  obtain ⟨trace, result⟩ := same.only _ _ observed.projected
  have ds := (congrArg ControllerPath.decisions trace).trans
    (same.checked.used.2.symm.trans used.2)
  have path := (TypedPath.law _ _ _ link _ _ ok.admitted).2.1 t (ds.symm ▸ used)
  exact ⟨path, ⟨vs, s, same, expected⟩, ds, (congrArg report result).trans expected, observed⟩

theorem law : Law := by
  refine ⟨available, ?_⟩
  intro c name link valid M i ok
  obtain ⟨_, seen⟩ := valid.1
  have record := bound link valid ok seen
  refine ⟨⟨_, record⟩, fun _ => bound link valid ok, ?_⟩
  intro ws y run
  obtain ⟨blocks, endState⟩ := record.image.fixed _ _ run
  exact ⟨(congrArg ControllerPath.decisions blocks).trans record.decisions,
    (congrArg report endState).trans record.output⟩

end MVCC.TagImage
