-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OrderedSpec
import UpdateExamples
import Map
import MutPrepare

namespace MutCursor.Singleton
open Spec Direct.Example
open Scan (ok absent present)

noncomputable def slices : Profile :=
  ⟨false, bc, ⟨rfl, rfl⟩, ByteKeys.total cfg⟩

noncomputable def last : Plan :=
  ⟨job, current, byteSeparator none, job.start, [], job.reply, job.requests,
    [far], 999, none, []⟩

-- Open the tree created by the update controller at its first entry.
-- The empty byte string is a key. Removing it returns both guards and
-- leaves no root. Closing cannot apply the deletion a second time.
theorem removeLast {p} (checked : Ordered.specs.property p) (z : Storage slices) :
    ∃ db t j first log events,
      let i : Image := ⟨db, 0, some t⟩
      let start := clean i.root first
      let finish := reseeking j.root []
      Created db ∧ Open false i.root .unbounded (ok start.live) log ∧
      Public .removeNext start [] (ok (present (last.guards 0 ([], content))))
        finish false events ∧
      Applied slices i last 0 j ∧ OldPair slices i last 0 ([], content) ∧
      ReturnedGuards slices i (ok (present (last.guards 0 ([], content)))) ([], content)
        (fun v => Update.Guard.Drops false bc v job 0) ∧
      Deleted slices i j ([], content) [] [] ∧ j.view = none ∧
      Finished finish false accepted finish [] := by
  have laws : Law := checked.2.2.2.2.1.edits
  have changes := checked.1
  obtain ⟨_, _, _, db, created, _⟩ :=
    createOne changes.1.2.2.2.1 changes.2.2.1
  obtain ⟨_, _, stored, t, name, items, base⟩ := (show Created db from created)
  let i : Image := ⟨db, 0, some t⟩
  have valid : Valid slices i := ⟨base.2.1, by
    change t.rows.length < 2 ^ 64
    rw [items]
    decide⟩
  obtain ⟨pos, l, r, log, _, path, split, opened⟩ :=
    laws.opening.success _ _ valid false .unbounded trivial
  have cut : Scan.Cut slices.cmp (boundary false .unbounded) [] rows :=
    ⟨fun _ h => (by cases h), fun _ _ => rfl⟩
  obtain ⟨rfl, rfl⟩ := split.2.2 [] rows items cut
  rcases laws.removing _ _ valid _ _ _ path .right reliable prior with
    stop | hit | fail
  · cases stop.1
  · obtain ⟨tree, x, e, u, v, events, pick, follow⟩ := hit
    have same : t = tree := Option.some.inj pick.view
    cases same
    have gap : Scan.AtGap bc db 0 t x [] rows := pick.here
    cases gap
    have rm : Remove .right [] [([], content)] e u v := pick.step
    cases rm
    have install : TreeFlow.RemovePath.Install bc
        (PageLog.final current job.requests) job.reply none [] := by
      unfold TreeFlow.RemovePath.Job.reply
      rw [choice]
      exact .empty
    have grant : Granted slices i t ⟨[], ⟨t.root, 0, t.rows.length⟩⟩ 0 last :=
      ⟨MapProof.separator_law.1 cfg, base, rfl, name.symm, rfl, rfl, name.symm,
        rfl, rfl, .start (ready stored), install⟩
    obtain ⟨j, applied, old, deleted, ran⟩ := follow.1 last grant
    have noneLeft : j.view.map View.root = none := applied.2.2.2.2.2.1
    have gone : j.view = none := by
      cases h : j.view with
      | none => rfl
      | some _ => rw [h] at noneLeft; cases noneLeft
    have done : Ready slices j (reseeking j.root []) [] [] :=
      .postponed applied.2.2.2.2.2.2.2.1 deleted.2.1 deleted.2.2.2.2.2.1
    refine ⟨db, t, j, pos, log, _, created, opened, ran, applied, old,
      laws.guards.remove _ _ _ _ _ grant.cfg grant.slot old, deleted, gone, ?_⟩
    rcases laws.closing _ _ _ _ _ done z false with closed | bad
    · obtain ⟨_, _, _, state, tail, saved, _, _, finished⟩ := closed
      generalize eq : reseeking j.root [] = s at saved
      cases saved with
      | idle => cases eq; exact finished
      | flushed => cases congrArg State.run eq
    · obtain ⟨_, _, _, _, _, eq, _⟩ := bad
      cases congrArg State.run eq
  · obtain ⟨_, _, visit, _⟩ := fail
    exact False.elim visit.unreliable

end MutCursor.Singleton
