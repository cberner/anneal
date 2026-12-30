-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Operations
import WorldProof

namespace MVCC.Isolation
open Reclaim
variable {M : Type} {a : Api M} {x y : World M} {s : Snapshot M}

theorem Registered.readers (h : Registered a x s) (r : Readers M) :
    Registered a (x.readers r) s := ⟨h.backed, h.bound, h.pending⟩

theorem Valid.withReaders (ok : Valid a x) {r : Readers M} (valid : r.Valid)
    (held : ∀ s, r.Holds s → s = x.current.user ∨ x.db.readers.Holds s) :
    Valid a (x.readers r) := by
  refine ⟨ok.sound, valid, ok.saves, ok.tracked,
    ok.current.readers r, ok.base.readers r,
    ?_, ok.system, ok.localSystem, ?_⟩
  · intro s witness
    cases witness with
    | inl guard =>
      cases held s guard with
      | inl eq => subst s; exact ok.current.readers r
      | inr old => exact (ok.pins s (.inl old)).readers r
    | inr save => exact (ok.pins s (.inr save)).readers r
  · intro w active
    have writer := ok.writer w active
    exact ⟨⟨active, writer.issued.2⟩, writer.allocated, writer.tree,
      writer.fromPast, writer.source, writer.origin⟩

theorem Valid.acquire (ok : Valid a x) : Valid a x.acquire := by
  have made := Readers.installed ok.readers x.current.user
  refine ok.withReaders made.1 ?_
  intro s holds
  let ⟨i, g, atI, eq⟩ := holds
  cases made.2.2.2.2.2.2 i g atI with
  | inl added => exact .inl (eq.symm.trans added.2)
  | inr other => exact .inr ⟨i, g, other.2, eq⟩

theorem Reading.stable {op} (step : Reading a x op y) (ok : Valid a x) :
    Stable a x y ∧ y.db.writer = x.db.writer := by
  cases step with
  | begin => exact ⟨⟨ok.acquire, ok.stays rfl, rfl⟩, rfl⟩
  | failed | reject | answer => exact ⟨⟨ok, ok.stays rfl, rfl⟩, rfl⟩
  | attach parent k atI live valid found =>
    have next := Readers.attached ok.readers atI k
    have good := ok.withReaders next.1 (fun _ h => .inr (next.2.2.2.1.holds h))
    exact ⟨⟨good, ok.stays rfl, rfl⟩, rfl⟩
  | owned parent action atI _ _ _ =>
    have next := (Readers.delivered ok.readers atI action.output).2
    have good := ok.withReaders next.valid (fun _ h => .inr (next.retained.holds h))
    exact ⟨⟨good, ok.stays rfl, rfl⟩, rfl⟩
  | drop h atI live =>
    have next := Readers.released ok.readers atI h
    have good := ok.withReaders next.1 (fun _ pin => .inr (next.2.2.1.holds pin))
    exact ⟨⟨good, ok.stays rfl, rfl⟩, rfl⟩

theorem SameWriter.refl (x : World M) : SameWriter x x :=
  ⟨fun eq => eq, fun w h => ⟨w, h, rfl⟩⟩

theorem Registered.savepoints (h : Registered a x s) (saves : Saves M) :
    Registered a (x.savepoints saves) s := ⟨h.backed, h.bound, h.pending⟩

theorem Valid.withSaves (ok : Valid a x) {saves : Saves M} (order : saves.Ordered)
    (held : ∀ s, saves.Holds s → s = x.current.user ∨ x.tracker.saves.Holds s) :
    Valid a (x.savepoints saves) := by
  refine ⟨ok.sound, ok.readers, order, ok.tracked,
    ok.current.savepoints _, ok.base.savepoints _,
    ?_, ok.system, ok.localSystem, ?_⟩
  · intro s witness
    cases witness with
    | inl guard => exact (ok.pins s (.inl guard)).savepoints _
    | inr save =>
      cases held s save with
      | inl eq => subst s; exact ok.current.savepoints _
      | inr old => exact (ok.pins s (.inr old)).savepoints _
  · intro w active
    have writer := ok.writer w active
    exact ⟨writer.issued, writer.allocated, writer.tree, writer.fromPast, writer.source, writer.origin⟩

theorem Valid.saving (ok : Valid a x) (own : Bool) :
    Valid a (x.savepoints (x.tracker.saves.add x.current.user own)) := by
  apply ok.withSaves
  · apply ok.saves.add
    intro p mem
    have saved : x.holds p.snap :=
      .inr (List.mem_map.mpr ⟨p, mem, rfl⟩)
    exact (ok.pins _ saved).bound
  · exact fun _ h => Saves.holds_add.mp h

end MVCC.Isolation
