-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SubmitImageClient
import TagImageProof
import SubmitRunProof

namespace MVCC.SubmitImage
open SubmitRun SubmitCalls

theorem available (q t) (r : Replies) : ∃ i : Calls TagImage.Memory, Started i q t r := by
  obtain ⟨a, b, c, d⟩ := SubmitRun.Client.entered r.route.failed
  obtain ⟨arm, disarmed, invalid⟩ := SubmitRun.Client.latchActions
  have finalCase : (onDrop r.route.failed).passes := by
    cases r.route.failed
    · exact disarmed
    · exact invalid
  obtain ⟨_, call⟩ := TagImage.available _ a
  obtain ⟨_, enter⟩ := TagImage.available _ b
  obtain ⟨_, latch⟩ := TagImage.available _ c
  obtain ⟨_, release⟩ := TagImage.available _ d
  obtain ⟨_, enabled⟩ := TagImage.available _ arm
  obtain ⟨_, action⟩ := TagImage.available _ finalCase
  obtain ⟨_, dispatch⟩ := TagImage.available _ (SubmitRun.Client.dispatch q t r)
  exact ⟨⟨_, _, _, _, _, _, _⟩, dispatch, latch, enabled, release, action, enter, call⟩

variable {M : Type} {i : Calls M} {q t : Bool} {r : Replies} {s : Stack}

theorem link (start : Started i q t r) (done : Completed q t r s) : Linked i q t r s := by
  have links := Links.law.allFinishMir
  obtain ⟨a, b, c, d⟩ := entered r.route.failed
  have last := start.action
  have saved := done.action
  refine ⟨TagImage.bound Links.law.allCommitMir.link_helper (dispatch _ _ _) start.dispatch
    done.dispatch, TagImage.bound links.link_latched c start.latch done.latch,
    TagImage.bound links.link_armLatch actions.1 start.arm done.arm,
    TagImage.bound links.link_latchDrop d start.release done.release, ?_,
    TagImage.bound links.link_checkedCommit b start.enter done.enter,
    TagImage.bound links.link_commit a start.call done.call⟩
  cases h : r.route.failed <;> rw [h] at last saved
  · exact TagImage.bound links.link_disarmLatch actions.2.2 last saved
  · exact TagImage.bound links.link_invalidate actions.2.1 last saved

theorem applyTo (start : Started i q t r) (raw : Bound q t r.route s) :
    Applied i q t r s := by
  have seen := SubmitCalls.seen raw
  have linked := link start (SubmitRun.bound.mp raw)
  refine ⟨linked, raw, seen, SubmitRun.selected.mp raw, seen.store, ?_⟩
  rw [seen.store, linked.call.output]
  rfl

theorem law : Law := by
  refine ⟨available, ?_⟩
  intro M i q t r start
  obtain ⟨s, first⟩ := SubmitCalls.available q t r.route
  have applied := applyTo start first
  refine ⟨⟨s, applied⟩, fun _ => applyTo start, ?_⟩
  intro k u a other
  obtain ⟨z, second⟩ := SubmitCalls.available k u a.route
  have again := applyTo other second
  have same := ((TypedSteps.law MirEvidenceCommitMir.body_helper).2 _).2 _ _
    again.link.dispatch.checked.used applied.link.dispatch.checked.used
  exact SubmitRun.stage second first same

end MVCC.SubmitImage
