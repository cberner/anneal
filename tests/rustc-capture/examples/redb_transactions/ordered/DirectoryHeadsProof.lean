-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DirectoryHeadsClient
import SharedViewProof
import WriteDirectoryProof

namespace MVCC.DirectoryHeads
open Reclaim Isolation PublicMap
open OrderedTrees (Directory)
open GuardOps (State)

variable {f : File} {x y : State} {s : ServiceOps.State} {w : Draft Rows} {j : Work}

theorem keep {r a b} (dir : Directory f a r)
    (frame : Frame (api f).config.links (seed r) a b) : Directory f b r := by
  obtain ⟨n, v, held⟩ := dir
  exact ⟨n, v, TreeStorage.kept held (SharedView.directoryFrame frame)⟩

theorem initial (f : File) (pool : Pool) : Head f (World.empty [] pool) := by
  refine ⟨⟨0, none, trivial, rfl⟩, ?_, ?_⟩
  · intro v held
    cases held with
    | inl owned => obtain ⟨_, _, eq, _⟩ := owned; cases eq
    | inr saved => cases saved
  · intro w live
    cases live

theorem Head.begin (h : Head f x) : Head f x.start := by
  refine ⟨h.current, h.held, ?_⟩
  intro w live
  have eq : Writers.start x.db = w := Option.some.inj live
  subst w
  exact h.current

theorem Head.readers (h : Head f x) {r : Readers Rows}
    (same : ∀ v, r.Holds v → v = x.current.user ∨ x.db.readers.Holds v) :
    Head f (x.readers r) := by
  refine ⟨h.current, ?_, h.draft⟩
  intro v live
  cases live with
  | inl owner =>
    cases same v owner with
    | inl eq => subst v; exact h.current
    | inr held => exact h.held v (.inl held)
  | inr saved => exact h.held v (.inr saved)

theorem Head.read (h : Head f x) (ok : Valid (api f) x)
    {op} (event : Reading (api f) x op y) : Head f y := by
  cases event with
  | begin =>
    apply h.readers
    intro v held
    obtain ⟨i, g, atI, eq⟩ := held
    cases (Readers.installed ok.readers x.current.user).2.2.2.2.2.2 i g atI with
    | inl added => exact .inl (eq.symm.trans added.2)
    | inr other => exact .inr ⟨i, g, other.2, eq⟩
  | failed | reject | answer => exact h
  | attach parent k atI live valid found =>
    exact h.readers fun _ held => .inr ((Readers.attached ok.readers atI k).2.2.2.1.holds held)
  | owned parent action atI _ _ _ =>
    exact h.readers fun _ held =>
      .inr ((Readers.delivered ok.readers atI action.output).2.retained.holds held)
  | drop handle atI live =>
    exact h.readers fun _ pin => .inr ((Readers.released ok.readers atI handle).2.2.1.holds pin)

theorem Head.savepoints (h : Head f x) {saves : Saves Rows}
    (same : ∀ v, saves.Holds v → v = x.current.user ∨ x.tracker.saves.Holds v) :
    Head f (x.savepoints saves) := by
  refine ⟨h.current, ?_, h.draft⟩
  intro v live
  cases live with
  | inl owner => exact h.held _ (.inl owner)
  | inr saved =>
    cases same v saved with
    | inl eq => subst v; exact h.current
    | inr other => exact h.held _ (.inr other)

theorem old (ok : Valid (api f) x) (ops : Actions (api f).config none x.work j)
    {v : Snapshot Rows} (reg : Registered (api f) x v) (dir : Directory f x.store v.root) :
    Directory f j.disk.arena.store v.root :=
  keep dir ((ops.effect ok.sound).2.2 _ True.intro reg.backed.image).2.2.2.1

theorem Head.edit (h : Head f x) (ok : Valid (api f) x)
    (ops : Actions (api f).config none x.work j) (c : Change Rows)
    (dir : Directory f j.disk.arena.store c.root) : Head f (x.edit w c j) := by
  refine ⟨old ok ops ok.current h.current, ?_, ?_⟩
  · exact fun v live => old ok ops (ok.pins v live) (h.held v live)
  · intro u active
    have eq : Writers.advance w c = u := Option.some.inj active
    subst u
    exact dir

theorem Head.admin (h : Head f x) (ok : Valid (api f) x)
    (op : Admin (api f) x y) : Head f y := by
  cases op with
  | failedStart issued free => cases issued <;> exact ⟨h.current, h.held, h.draft⟩
  | openTable | forget | paginate => exact ⟨h.current, h.held, h.draft⟩
  | save => exact h.savepoints fun _ mem => Saves.holds_add.mp mem
  | drop => exact h.savepoints fun _ mem => .inr (Saves.holds_drop mem)
  | delete => exact h.savepoints fun _ mem => .inr mem
  | @system w j root active ops same =>
    let user := w.version.user
    let c := change .relocate user.root user.data root j w.pending
    have edit := h.edit (w := w) ok ops c (keep (h.draft w active) same.1)
    exact ⟨edit.current, edit.held, edit.draft⟩

theorem Head.stage (h : Head f x) (ok : Valid (api f) x)
    (usable : NativeDispatch.Usable (api f) x s) (active : x.active w)
    (edits : StagedEdits.Law) (events : TableEvents.Law)
    {c t} (step : StagedEdits.Call f x s w c j t) : Head f (x.edit w c j) := by
  have link := (usable (ok.writer w active).issued.2.2.2.2).aligned.memory
  have ops := ((edits _ _ _ _ ok usable active).2 _ _ _ step).1
  apply h.edit ok (ops.actions ok.sound link).1 c
  obtain ⟨n, dir, held⟩ := h.draft w active
  cases step with
  | edit opened call apart =>
    exact ⟨n, dir, TreeStorage.kept held (PageLineage.preserve call.memory _ _ apart)⟩
  | create closed call named missing descriptor =>
    obtain ⟨level, view, next, _⟩ := (events _ _ _ _ _ _ _ _ _ _ _ ok.sound link call).output
    exact ⟨level, view, next⟩
  | move opened same legal run service =>
    exact ⟨n, dir, TreeStorage.kept held (MoveStore.separate service)⟩

theorem law (edits : StagedEdits.Law) (events : TableEvents.Law) : Law := by
  intro f
  refine ⟨initial f, ?_⟩
  intro x ok h
  refine ⟨h.begin, ⟨h.current, h.held, h.draft⟩, fun _ _ => h.read ok,
    fun _ => h.admin ok, ?_⟩
  intro s w usable active
  refine ⟨fun _ _ _ => h.stage ok usable active edits events, ?_⟩
  intro p system reset u ps j t live back calls
  have link := (usable (ok.writer w active).issued.2.2.2.2).aligned.memory
  let ⟨once, own, roll, mem⟩ := RollbackOps.restored back ok.sound link
  have fresh := calls.actions roll.2.1.1
    ⟨mem.hash, mem.blocks, mem.contents, mem.shards, mem.tracker⟩
  have ops := (ok.sound.roll once own).1.trans fresh.1
  have saved : x.holds p.snap := .inr live.holds
  have restoredDir := old ok ops (ok.pins _ saved) (h.held _ saved)
  have edit := h.edit (w := w) ok ops (restored p system j) restoredDir
  exact ⟨edit.current, edit.held, edit.draft⟩

end MVCC.DirectoryHeads
