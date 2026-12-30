-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BarrierImageClient
import DeviceImageProof
import BarrierRunProof

namespace MVCC.BarrierImage
open MirEvidencePublishMir BarrierRun TypedCalls

theorem available (io : Bool) : ∃ i : Sample, Started i io := by
  have yes := BarrierRun.Client.returned io
  cases h : execute io with
  | none => rw [h] at yes; cases yes
  | some pair =>
    obtain ⟨vs, s⟩ := pair
    exact ⟨⟨input io vs s, DeviceImage.tracked State⟩,
      DeviceImage.law.2 _ _ (device io) State.phase monitor _ _ _ _ _ h⟩

variable {M : Type} {i : CallOf M} {io : Bool} {t : Call}

theorem released {V : Type} {h : Header V} {v : Version V} {out : WriterMemory.Result V}
    {b p} {x : TypedPath.Input M} (checked : TypedPath.Checked b p x t)
    (done : HeaderFrames.ResultOf h v t out) : Released x h v out := by
  intro read frame start
  exact checked.effect _ read _ _ _ frame (start.symm ▸ done.2)

theorem applied (start : Started i io) (used : Uses body_barrier [Slots.bit io] t) :
    Applied i io t := by
  have image := DeviceImage.image start
  obtain ⟨vs, s, link⟩ := BarrierRun.observed used (initial ()) ((initial ()).slots false)
  obtain ⟨same, result⟩ := link.only _ _ image.projected
  have record : Uses body_barrier (ControllerPath.decisions i.input.blocks) t :=
    ⟨used.1, (congrArg ControllerPath.decisions same).symm ▸ link.checked.used.2⟩
  have checked := (TypedPath.law _ _ _ Links.law.allPublishMir.link_barrier
    _ _ start.admitted).2.1 t record
  refine ⟨used, checked, ?_, ?_, ?_, ?_⟩
  · unfold output
    rw [result]
    exact link.reply
  · unfold output
    rw [result]
    exact link.pages
  · exact fun V h v => released checked (((HeaderFrames.law _ h v).1 io).2 _ used)
  intro V h v
  obtain ⟨_, _, actual⟩ := BarrierRun.observed used h v
  have last := (actual.only _ _ image.projected).2
  dsimp only [output]
  rw [last]
  exact ⟨((HeaderFrames.law _ h v).1 io).2 _ used, actual.header, actual.released⟩

theorem law : Law := by
  refine ⟨available, ?_⟩
  intro M i io start
  obtain ⟨t, first⟩ := (BarrierRun.law io).1
  have got := applied start first
  refine ⟨⟨t, got⟩, fun _ => applied start, ?_⟩
  intro other again
  obtain ⟨_, alt⟩ := (BarrierRun.law other).1
  exact Option.some.inj ((applied again alt).reply.1.symm.trans got.reply.1)

end MVCC.BarrierImage
