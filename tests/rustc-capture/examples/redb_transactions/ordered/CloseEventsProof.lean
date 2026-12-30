-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CloseEventsClient
import PublishHeadsProof

namespace MVCC.CloseEvents
open Reclaim Isolation PublicMap DirectoryHeads
open GuardOps (State)

theorem law (writes : WriteDirectory.Law) : Law := by
  intro f x s ok usable h
  have laws := PublicMap.laws f
  have heads := PublishHeads.law f x ok h
  constructor
  · intro w quick req y t op
    have derived : NativeDispatch.Commit (api f) x s w quick req y t ∧ Head f y := by
      cases op with
      | directory quick m active mode closed ops =>
        have link := (usable (ok.writer _ active).issued.2.2.2.2).aligned.memory
        exact ⟨.directory quick m active mode closed ops,
          heads.1 _ _ _ (ops.actions ok.sound link).1⟩
      | @flush draft root binding j t _ _ _ _ _ _ write rest =>
        have active : x.active draft := by cases write; assumption
        let ⟨shape, data⟩ := writes _ _ _ _ _ _ _ _ _ ok usable (h.draft _ active) write
        have link := usable (ok.writer _ active).issued.2.2.2.2
        let ⟨dir, next, once, _⟩ := data.flush ok link
        have ready := (dir.stable laws ok).1
        let c := change .relocate root draft.version.user.data draft.version.system j none
        have fresh : Head f (x.flushed draft root j) :=
          h.edit (w := draft) ok dir.ops c shape
        have call := (rest.refine laws ready next rfl data.closed rfl once).1
        exact ⟨.flush data rest, (PublishHeads.law f _ ready fresh).2.2 _ _ _ _ _ rfl call⟩
    have run := derived.1.refine laws ok usable
    exact ⟨derived.1, derived.2, run.2.1,
      ((Driver.dispatchLaw _ _ _ _ _ laws ok).1 quick req run.1).2⟩
  · intro w r y t op
    have run := op.refine ok usable
    exact ⟨heads.2.1 w r y run.1, run.2.1,
      ((Driver.dispatchLaw _ _ _ _ _ laws ok).2 r run.1).2⟩

end MVCC.CloseEvents
