-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DraftMoves

namespace MVCC.DraftPages
open Reclaim Isolation PublicMap TreeStorage
open GuardOps (State)
open StagedEdits (current)
open OrderedTrees (Directory)

variable {f : File} {x : State} {s : ServiceOps.State} {w : Draft Rows}
  {j : Work} {t : MemoryOps.State} {c : Change Rows}

theorem directory {h i : Work} {source root}
    (start : From f source h root) (dir : Directory f h.disk.arena.store root)
    (progress : Forward f source h i)
    (same : Frame (children f.format) (seed root) h.disk.arena.store i.disk.arena.store) :
    From f source i root := by
  obtain ⟨n, v, held⟩ := dir
  exact start.kept progress ⟨n, v, kept held same⟩ same

theorem change (events : TableEvents.Law) (moves : MoveTable.Law)
    (ready : PublicDriver.Ready f x s) (paths : Tracked f x)
    (active : x.active w) (edit : StagedEdits.Call f x s w c j t) :
    Tracked f (x.edit w c j) := by
  intro u live
  have eq : Writers.advance w c = u := Option.some.inj live
  subst u
  have ok := ready.valid.sound
  have writer := ready.valid.writer _ active
  have link := (ready.service writer.issued.2.2.2.2).aligned.memory
  obtain ⟨dir, data⟩ := paths w active
  have start := ready.roots.draft _ active
  cases edit with
  | edit opened call apart =>
    have effect := events _ _ _ _ _ _ _ _ _ _ _ ok link call
    have progress := advance ok writer.source (effect.actions.actions ok link).1
    exact ⟨directory dir start progress (PageLineage.preserve call.memory _ _ apart),
      data.edited progress effect⟩
  | @create e result v _ _ closed call named missing descriptor =>
    have effect := events _ _ _ _ _ _ _ _ _ _ _ ok link call
    have progress := advance ok writer.source (effect.actions.actions ok link).1
    have slot := (TableEvents.Client.create effect named missing TableBytes.law descriptor).2
    refine ⟨dir.edited progress effect, ?_⟩
    change From f x.source.root j
      (((api f).resolve j.disk.arena.store result.table).getD none)
    rw [slot]
    exact fun _ path => False.elim (vacant path)
  | @move a ret recv m _ _ opened same legal call service =>
    have result := (moves _ _ _ _ _ _ ok link legal).2 _ _ _ call
    have op := (result.2.2.2 _ _ _ service).1
    have progress := advance ok writer.source (op.actions ok link).1
    rw [same] at data
    exact ⟨directory dir start progress (MoveStore.separate service),
      moved ok link legal data progress result service⟩

theorem system (ready : PublicDriver.Ready f x s) (paths : Tracked f x)
    (active : x.active w) (root : Root) (op : SideWrites.Run f x s w j t) :
    Tracked f (metadata x w root j) := by
  intro v live
  let user := w.version.user
  let next := Isolation.change .relocate user.root user.data root j w.pending
  have eq : Writers.advance w next = v := Option.some.inj live
  subst v
  obtain ⟨dir, data⟩ := paths w active
  have writer := ready.valid.writer _ active
  have link := (ready.service writer.issued.2.2.2.2).aligned.memory
  obtain ⟨run, frame⟩ := SideWrites.law _ _ _ _ _ _ op
  have progress := advance ready.valid.sound writer.source
    (run.actions ready.valid.sound link).1
  refine ⟨directory dir (ready.roots.draft w active) progress
    (SharedView.directoryFrame frame.1), ?_⟩
  change From f x.source.root j
    ((api f).effective j.disk.arena.store w.version.user.root w.pending)
  have same := (PublicMap.laws f).stable _ _ _ frame.1
  rw [Api.effective, same]
  have table : Frame (children f.format) (seed (current f x w)) x.store j.disk.arena.store := by
    rw [current, Api.effective]
    cases stage : w.pending with
    | some r => exact frame.2 _ stage
    | none => exact fun _ hit => frame.1 _ (DirectoryMap.downstream hit)
  obtain ⟨n, v, held, _⟩ := writer.tree.2
  exact directory data ⟨n, v, held⟩ progress table

end MVCC.DraftPages
