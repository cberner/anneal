-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import NativeWitness
import HeaderFramesProof
import PublishRunClient
import TagRunProof

namespace MVCC.PublishRun

open MirEvidencePublishMir

-- The latest possible error reaches resize after all the tests in
-- the ready prefix. Split the trace there to reduce the frame fold
-- independently of evaluating the fallible call.
private theorem resize (force two : Bool) :
    Flow.trace PublishMir.publish (path (some force) two .resize) =
      some ((Publication.ready (some force) two true).dropLast ++
        [Flow.arm 102 1, Flow.errorExit 105 102,
          .branch (.lit 0) 0, .returned (.result 105)]) := by
  cases force <;> cases two <;> rfl

private theorem stopped (f : Fault) {M : Type} (h : Header M) (v : Version M) :
    WriterMemory.execute h v body_publish (failure f).path = some ⟨h, [], true⟩ := by
  obtain ⟨⟨shrink, two, shrunk, valid⟩, e, step⟩ := f
  change WriterMemory.execute h v body_publish (path shrink two e) = _
  rw [WriterMemory.execute, Links.law.allPublishMir.link_publish.events]
  cases shrink with
  | none =>
    have off : shrunk = false := by
      cases shrunk
      · rfl
      · cases valid rfl
    subst shrunk
    cases e <;> cases two <;> first
      | (change false = true at step; cases step)
      | rfl
  | some force =>
    cases e with
    | resize =>
      rw [resize]
      cases force <;> cases two <;> rfl
    | _ =>
      cases force <;> cases two <;> first
        | (change false = true at step; cases step)
        | rfl

theorem unchanged (f : Fault) : Unchanged f := by
  intro M h v
  exact HeaderFrames.checks Links.law.allPublishMir.link_publish (stopped f h v)

theorem law : Law := by
  have link := Links.law.allPublishMir.link_publish
  exact ⟨fun cfg => TagRun.proved (c := success cfg.shrink cfg.two cfg.shrunk)
      link (Client.successful cfg),
    fun f => ⟨TagRun.proved (c := failure f) link (Client.failed f), unchanged f⟩⟩

end MVCC.PublishRun
