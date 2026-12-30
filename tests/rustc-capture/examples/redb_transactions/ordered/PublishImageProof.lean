-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublishImageClient
import BarrierImageProof
import TagImageProof
import PublishRunProof
import PublishSiteProof

namespace MVCC.PublishImage
open TypedCalls MirEvidencePublishMir DurableCalls

theorem available (quick : Bool) (p : Path) :
    ∃ i : TagImage.Invocation TagImage.Memory, Started i quick p := by
  apply TagImage.available
  cases p with
  | disk e => exact PublishRun.Client.failed (e.effective quick)
  | write cfg _ => exact PublishRun.Client.successful { cfg with two := quick || cfg.two }

theorem proof (quick : Bool) (p : Path) : (p.atMemory quick).Proven := by
  cases p with
  | disk e => exact (PublishRun.law.2 (e.effective quick)).1
  | write cfg _ => exact PublishRun.law.1 { cfg with two := quick || cfg.two }

theorem header {V : Type} (h : Header V) (v : Version V) (quick : Bool) (p : Path) :
    HeaderFrames.Checks h v body_publish (p.memory quick) (installed h v p.io) := by
  cases p with
  | disk e => exact PublishRun.unchanged (e.effective quick) V h v
  | write cfg _ => exact (HeaderFrames.law V h v).2.2 cfg quick

variable {M : Type} {i : TagImage.Invocation M} {quick : Bool} {p : Path} {t : Call}

theorem applied (start : Started i quick p) (used : Uses body_publish (p.memory quick) t) :
    Applied i quick p t := by
  have valid := proof quick p
  have seen : (p.atMemory quick).Seen t := by
    apply (valid.2.1 t).mp
    cases p <;> exact used
  have link : TagImage.Bound i (p.atMemory quick) t := by
    cases p <;> exact TagImage.bound Links.law.allPublishMir.link_publish valid start seen
  refine ⟨used, link, ?_, ?_, ?_⟩
  · rw [link.output]
    cases p <;> rfl
  · have reply := ((header (initial ()) ((initial ()).slots false) quick p).2 t used).1
    rw [errorAt, reply]
    cases p with
    | disk e => exact PublishSite.law (e.effective quick) t used
    | write => rfl
  · intro V h v
    have action := (header h v quick p).2 t used
    exact ⟨action, BarrierImage.released link.checked action⟩

theorem first (start : Started i quick p) : ∃ t, Applied i quick p t := by
  obtain ⟨_, used⟩ := (header (initial ()) ((initial ()).slots false) quick p).1
  exact ⟨_, applied start used⟩

theorem record (done : Applied i quick p t) :
    Uses body_publish (ControllerPath.decisions i.input.blocks) t := by
  have used := done.link.checked.used
  cases p <;> exact used

theorem law : Law := by
  refine ⟨available, ?_⟩
  intro M i quick p start
  obtain ⟨t, got⟩ := first start
  refine ⟨⟨t, got⟩, fun _ => applied start, ?_⟩
  intro q a other
  obtain ⟨u, again⟩ := first other
  have same := ((TypedSteps.law body_publish).2 _).2 u t (record again) (record got)
  exact ⟨TagRun.Cell.result.inj (again.result.symm.trans got.result),
    again.reason.symm.trans ((congrArg errorAt same).trans got.reason)⟩

end MVCC.PublishImage
