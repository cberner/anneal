-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SavedAbortClient
import SavedSpaceProof
import UndoLayoutProof
import CancelImageProof
import MemoryOpsProof

namespace MVCC.SavedAbort
open Reclaim PublicMap CancelImage RollbackOps.SpaceProof

variable {a : UndoLayout.File} {x : GuardOps.State} {s : ServiceOps.State} {j : Job}
  {t : MemoryOps.State} {f : File} {q : UndoImage.Request}

theorem execute (valid : UndoLayout.Valid a) (ready : LiveDriver.Ready f x s)
    (physical : Services f a x s j q t) (same : q.change = a.resize q) (why) :
    RollbackOps.Unwind j.work j.alloc (input why q) j.order t ∧ Final a j q t := by
  have pre := ready.publicState
  have link := pre.service (pre.valid.writer _ physical.active).issued.2.2.2.2
  obtain ⟨actions, aligned⟩ := physical.work.actions pre.valid.sound link.aligned.memory
  have sound := (actions.effect pre.valid.sound).1
  have storage := physical.storage
  rw [← same] at storage
  have order := physical.take
  unfold RollbackOps.Unwind Final input
  cases clean : q.io
  · rw [clean] at storage
    obtain ⟨z, free, action, out⟩ := storage
    obtain ⟨final, listed⟩ := RollbackOps.afterTake sound aligned order free
    have points := drain free aligned.contents
    have kept (eq : t.free = z.free) :
        ∀ r i, FileSpace.unused t.free r i ↔ RollbackOps.returned j.alloc j.order r i := by
      rw [eq]
      exact points
    cases h : q.change with
    | none =>
      rw [h] at action
      exact ⟨⟨order, z, free, action, out⟩, kept action.2⟩
    | some failed =>
      rw [h] at action
      cases failed with
      | true => exact ⟨⟨order, z, free, action, out⟩, kept action.2⟩
      | false =>
        obtain ⟨live, limit, cut, bits⟩ := action
        have geometry : SavedSpace.Ready a.format a.current a.saved (disk j) z :=
          ⟨valid.present, valid.saved, live, limit, listed.contents, (listed.ready final).2⟩
        obtain ⟨trace, effect⟩ := SavedSpace.law _ _ _ _ _ t geometry
        have result := effect cut bits
        exact ⟨⟨order, z, free, result.trim, out⟩, ⟨z, free, trace.mp cut, result⟩,
          fun r i => (result.pages r i).trans (and_congr (points r i) Iff.rfl)⟩
  · rw [clean] at storage
    exact ⟨⟨order, storage⟩, storage⟩

theorem law (driver : LiveDriver.Law) : Law := by
  intro a valid
  obtain ⟨sample, measured⟩ := UndoLayout.law _ valid
  obtain ⟨call, record⟩ := CancelImage.law driver
  constructor
  · intro x why io failed
    obtain ⟨i, first⟩ := call x.db.leak x.db.repair why (a.query io failed)
    obtain ⟨t, sizes⟩ := sample io failed
    exact ⟨i, t, sizes, first⟩
  intro M N x why q i reads start
  obtain ⟨actual, same⟩ := measured _ _ _ start.layout
  refine ⟨actual, same, ?_⟩
  intro f s j t ready service
  obtain ⟨unwind, final⟩ := execute valid ready service same why
  exact ⟨final, (record _ _ _ _ _ _ start.abort).2.2 f x s j t ready rfl rfl
    ⟨service.active, service.work, unwind⟩⟩

end MVCC.SavedAbort
