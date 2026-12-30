-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UndoCallsClient
import CallRecords
import RollFramesProof
import WriterAbortProof

namespace MVCC.UndoCalls
open TypedCalls MirEvidenceFinishMir

theorem check (io : Bool) : Runs body_checkLatch (latch io) :=
  records Links.law.allFinishMir.link_checkLatch (by cases io <;> rfl)

theorem growth (resize : Option Bool) : Runs body_rollGrowth (adjust resize) := by
  apply records Links.law.allFinishMir.link_rollGrowth
  cases resize with
  | none => rfl
  | some failed => cases failed <;> rfl

theorem main (io : Bool) (resize : Option Bool) :
    Runs body_rollback (rollback io resize) := by
  apply records Links.law.allFinishMir.link_rollback
  unfold rollback
  cases io <;> cases resize.getD false <;> rfl

theorem repair (old io : Bool) (resize : Option Bool) :
    Runs body_repair (flag old io resize) := by
  apply records Links.law.allFinishMir.link_repair
  unfold flag
  cases io || resize.getD false <;> cases old <;> rfl

theorem available (old io resize ps) : ∃ s, Bound old io resize ps s := by
  obtain ⟨t, entry⟩ := (check io).1
  obtain ⟨w, op⟩ := (main io resize).1
  obtain ⟨r, commit⟩ := (repair old io resize).1
  cases io with
  | true => exact ⟨⟨t, w, r, none⟩, entry, op, commit, trivial⟩
  | false =>
    obtain ⟨pages, taken⟩ := (RollFrames.law ps).1
    obtain ⟨layout, calls⟩ := (growth resize).1
    exact ⟨⟨t, w, r, some ⟨pages, layout⟩⟩, entry, op, commit, taken, calls⟩

theorem reply (io : Bool) (resize : Option Bool) :
    (MirView.trace body_rollback (rollback io resize)).bind Flow.reply =
      some (io || resize.getD false) := by
  unfold rollback
  cases io <;> cases resize.getD false <;> rfl

theorem growthResult (resize) :
    (MirView.trace body_rollGrowth (adjust resize)).bind Flow.reply =
      some (resize.getD false) := by
  cases resize with
  | none => rfl
  | some failed => cases failed <;> rfl

end MVCC.UndoCalls
