-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderSteps
import PaginationProof

namespace MVCC.Isolation
open Reclaim

variable {M : Type} {a : Api M} {x y : World M} {w : Draft M} {s : Snapshot M}

theorem Valid.continueWriter (ok : Valid a x) (free : Writers.continuable x.db) :
    Stable a x x.start ∧ Writers.Opened x.db := by
  have fresh := Writers.continuing x.db free
  have reg : ∀ t, Registered a x t → Registered a x.start t :=
    fun _ h => ⟨h.backed, h.bound, h.pending⟩
  refine ⟨⟨?_, ok.stays rfl, rfl⟩, fresh⟩
  refine ⟨Sound.start ok.sound.inventory _, ok.readers, ok.saves, ok.tracked,
    reg _ ok.current, reg _ ok.base, fun _ h => reg _ (ok.pins _ h),
    ok.system, ok.localSystem, ?_⟩
  intro w active
  have eq : Writers.start x.db = w := Option.some.inj active
  subst w
  exact ⟨fresh.1, rfl, ⟨(fun h => by cases h), ok.current.backed.tree⟩,
    ok.current.bound, ok.current.backed, rfl⟩

theorem Valid.start (ok : Valid a x) (free : Writers.canStart x.db) :
    Stable a x x.start ∧ Writers.Opened x.db :=
  ok.continueWriter ⟨free.1, free.2.1, free.2.2.1⟩

theorem Valid.opened (ok : Valid a x) : Valid a x.opened := by
  have reg : ∀ s, Registered a x s → Registered a x.opened s :=
    fun _ h => ⟨h.backed, h.bound, h.pending⟩
  refine ⟨ok.sound, ok.readers, ok.saves, ok.tracked, reg _ ok.current,
    reg _ ok.base, fun _ h => reg _ (ok.pins _ h), ok.system, ok.localSystem, ?_⟩
  intro w active
  have writer := ok.writer w active
  exact ⟨writer.issued, writer.allocated, writer.tree, writer.fromPast, writer.source, writer.origin⟩

theorem Valid.forget (ok : Valid a x) (table : Bool) :
    Valid a (x.forget table) := by
  have reg : ∀ s, Registered a x s → Registered a (x.forget table) s :=
    fun _ h => ⟨h.backed, h.bound, h.pending⟩
  refine ⟨ok.sound, ok.readers, ok.saves, ok.tracked, reg _ ok.current,
    reg _ ok.base, fun _ h => reg _ (ok.pins _ h), ok.system, ok.localSystem, ?_⟩
  intro w active
  have writer := ok.writer w active
  exact ⟨⟨active, writer.issued.2⟩, writer.allocated, writer.tree, writer.fromPast,
    writer.source, writer.origin⟩

theorem Valid.failedStart (ok : Valid a x) (free : Writers.canStart x.db) (b : Bool) :
    Stable a x (x.failedStart b) ∧ (x.failedStart b).db.readers = x.db.readers ∧
      SameWriter x (x.failedStart b) := by
  have idle : ∀ w, x.active w → False := by
    intro w active
    have bad := free.1.symm.trans active
    cases bad
  have reg : ∀ t, Registered a x t → Registered a (x.failedStart b) t := by
    cases b <;> exact fun _ h => ⟨h.backed, h.bound, h.pending⟩
  cases b <;> refine ⟨⟨?_, ok.stays rfl, rfl⟩, rfl, SameWriter.refl _⟩ <;>
    exact ⟨Sound.start ok.sound.inventory _, ok.readers, ok.saves, ok.tracked,
      reg _ ok.current, reg _ ok.base, fun _ h => reg _ (ok.pins _ h),
      ok.system, ok.localSystem, fun _ h => False.elim (idle _ h)⟩

-- Separate public data changes, staged system operations and restore
-- from the common advance of the allocation ledger and private draft.
def advance (x : World M) (w : Draft M) (c : Change M) (j : Work)
    (fromSnap : Snapshot M) (saves : Saves M) (dirty : Bool)
    (restoredId : Option Nat) : World M :=
  ⟨Writers.edit x.db w c, { x.tracker with saves := saves }, j, fromSnap,
    dirty, restoredId, x.missedPin⟩

theorem Valid.advance (ok : Valid a x) (laws : Laws a) (live : x.active w)
    {c : Change M} {j : Work} {saves : Saves M} (dirty : Bool)
    (restoredId : Option Nat) (based : Based x.current.user s restoredId)
    (run : Actions a.config none x.work j)
    (pages : c.allocated = j.ledger.members)
    (after : a.privateTree j.disk.arena.store c.root c.pending c.data)
    (source : Backed a x.disk s) (past : s.id ≤ x.now)
    (ordered : saves.Ordered) (held : ∀ z, saves.Holds z → x.tracker.saves.Holds z) :
    Stable a x (advance x w c j s saves dirty restoredId) := by
  have ready := ok.writer w live
  have steps := run.effect ok.sound
  have reg : ∀ z, Registered a x z →
      Registered a (Isolation.advance x w c j s saves dirty restoredId) z :=
    fun _ h => ⟨h.backed.steps laws steps, h.bound, h.pending⟩
  refine ⟨⟨steps.1, ok.readers, ordered, ok.tracked,
    reg _ ok.current, reg _ ok.base, ?_,
    (steps.2.2 _ True.intro ok.system).2.2.1,
    fun valid => (steps.2.2 _ True.intro (ok.localSystem valid)).2.2.1, ?_⟩, ?_, rfl⟩
  · intro z ref
    apply reg
    apply ok.pins
    exact ref.elim Or.inl (fun saved => .inr (held z saved))
  · intro v active
    have eq : Writers.advance w c = v := Option.some.inj active
    subst v
    exact ⟨(Writers.private_state x.db ready.issued c).1,
      pages, after, past, source.steps laws steps, based⟩
  · intro z held
    exact (steps.2.2 _ True.intro (ok.pins z held).backed.image).2.2.2

theorem Valid.edit (ok : Valid a x) (laws : Laws a) (active : x.active w)
    {c : Change M} {j : Work} (run : Actions a.config none x.work j)
    (pages : c.allocated = j.ledger.members)
    (after : a.privateTree j.disk.arena.store c.root c.pending c.data) :
    Stable a x (x.edit w c j) := by
  have live := ok.writer w active
  exact ok.advance laws active true x.restoredId live.origin run pages after live.source
    live.fromPast ok.saves (fun _ h => h)

theorem Admin.stable (step : Admin a x y) (laws : Laws a) (ok : Valid a x) :
    Stable a x y ∧ y.db.readers = x.db.readers ∧ SameWriter x y := by
  cases step with
  | failedStart b free => exact ok.failedStart free b
  | openTable => exact ⟨⟨ok.opened, ok.stays rfl, rfl⟩, rfl, SameWriter.refl x⟩
  | forget table _ =>
    exact ⟨⟨ok.forget table, ok.stays rfl, rfl⟩, rfl, SameWriter.refl x⟩
  | save own _ _ => exact ⟨⟨ok.saving own, ok.stays rfl, rfl⟩, rfl, SameWriter.refl x⟩
  | drop n =>
    exact ⟨⟨ok.withSaves (ok.saves.drop n) (fun _ h => .inr (Saves.holds_drop h)),
      ok.stays rfl, rfl⟩, rfl, SameWriter.refl x⟩
  | @delete w p active mem persistent =>
    exact ⟨⟨ok.withSaves (saves := x.tracker.saves.delete p.name) ok.saves
      (fun _ h => .inr h), ok.stays rfl, rfl⟩, rfl, SameWriter.refl x⟩
  | paginate part _ =>
    exact ⟨⟨ok.paginate part, ok.stays rfl, rfl⟩, rfl, SameWriter.refl x⟩
  | @system w j root active ops same =>
    have live := ok.writer w active
    let user := w.version.user
    let c := change .relocate user.root user.data root j w.pending
    refine ⟨ok.advance (c := c) laws active x.dirty x.restoredId live.origin ops rfl
      (laws.keepPrivate live.tree same) live.source live.fromPast
      ok.saves (fun _ h => h), rfl, ?_, ?_⟩
    · intro idle
      have bad := idle.symm.trans active
      cases bad
    · intro v cur
      have eq : w = v := Option.some.inj (Eq.trans (Eq.symm active) cur)
      subst v
      exact ⟨Writers.advance w c, rfl, rfl⟩

theorem Mutation.stable {c : Change M} (step : Mutation a x c y)
    (laws : Laws a) (ok : Valid a x) :
    Stable a x y ∧ y.db.readers = x.db.readers ∧ Private a x c y := by
  cases step with
  | update k v old directory table m system active ops found tree =>
    let ⟨after, effect⟩ := laws.update _ _ _ _ _ _ _ _ _ (ok.writer _ active).tree.2 tree
    exact ⟨ok.edit laws active ops rfl ⟨fun _ => found, after⟩,
      rfl, _, active, effect, rfl⟩
  | bulk ps directory system pending m active ops effects tree =>
    exact ⟨ok.edit laws active ops rfl tree, rfl, _, active, effects, rfl⟩
  | move root system pending active ops found tree =>
    have after := laws.relocate _ _ _ _ _ (ok.writer _ active).tree.2 tree
    exact ⟨ok.edit laws active ops rfl ⟨found, after⟩,
      rfl, _, active, rfl, rfl⟩
  | @restore w j p system reset active live once own ops =>
    have saved := ok.pins _ (.inr live.holds)
    have run := (ok.sound.roll once own).1.trans ops
    have after := saved.backed.steps laws (run.effect ok.sound)
    exact ⟨ok.advance (c := restored p system j) (saves := x.tracker.saves.restore p)
      laws active true (some p.snap.id) rfl run rfl ⟨(fun h => by cases h), after.tree⟩
      saved.backed saved.bound ok.saves (fun _ h => h), rfl, w, active, ⟨rfl, rfl, rfl⟩, rfl⟩

theorem operations : Operations :=
  fun _ _ _ laws ok => ⟨fun _ _ step => step.stable ok, ok.start,
    fun _ step => step.stable laws ok, fun _ _ step => step.stable laws ok⟩

end MVCC.Isolation
