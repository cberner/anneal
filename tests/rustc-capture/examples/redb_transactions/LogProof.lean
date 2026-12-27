-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Across

namespace MVCC.Isolation

variable {M : Type} {a : Api M} {x y : World M} {e : Event M}
  {op : Access} {r : Log M}

theorem Reflects.initial (ok : Valid a x) :
    Reflects a x (Log.fromWorld a.table x) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · intro i g atI
    change (x.db.readers.active i).map Registration.snap = _
    rw [atI]
    rfl
  · intro i ge
    change (x.db.readers.active i).map Registration.snap = _
    cases atI : x.db.readers.active i with
    | none => rfl
    | some g => exact False.elim (Nat.not_lt_of_ge ge (ok.readers i g atI).1)

theorem Reflects.guard (ref : Reflects a x r)
    {i : Nat} {h : Handle} {s : Snapshot M} (owns : x.owns i h s) :
    r.born i = some s := by
  let ⟨g, active, _, eq⟩ := owns
  exact (ref.active _ g active).trans (congrArg some eq)

theorem Reflects.fixed (ref : Reflects a x r) {t : Log M}
    (same : y.db.readers = x.db.readers) (births : t.born = r.born)
    (latest : y.current.user = t.visible) (base : y.base.user = t.fallback)
    (writer : (Log.fromWorld a.table y).pending = t.pending) : Reflects a y t := by
  refine ⟨latest, base, writer, ?_, ?_⟩
  · rw [same, births]
    exact ref.active
  · rw [same, births]
    exact ref.unused

theorem Reflects.retained (ref : Reflects a x r) {t : Readers M}
    (prior : Readers.Retains x.db.readers t) (growth : x.db.readers.next ≤ t.next) :
    Reflects a (x.readers t) r := by
  refine ⟨ref.visible, ref.durable, ref.writer, ?_,
    fun i ge => ref.unused i (Nat.le_trans growth ge)⟩
  intro i g atI
  let ⟨old, before, eq⟩ := prior i g atI
  exact (ref.active i old before).trans (congrArg some eq.symm)

theorem Take.accurate {s : Snapshot M} {action : Take}
    (result : Result a x.store s.root s.data)
    (seen : action.observed (a.read x.store s.root)) : action.correct a s.data := by
  cases action with
  | get k v => exact Answer.point.inj ((result _ _).mp seen).2
  | row l h rev prior back e =>
    let ⟨xs, returned, yielded⟩ := seen
    have eq : xs = a.scan s.data l h rev :=
      Answer.rows.inj ((result _ _).mp returned).2
    rw [eq] at yielded
    exact yielded
  | otherGet | otherRow | group | item => exact True.intro

theorem Reading.record (step : Reading a x op y) (laws : Laws a)
    (ok : Valid a x) (ref : Reflects a x r) :
    Log.agrees a r (.read op) ∧ Reflects a y (r.record a.table (.read op)) := by
  cases step with
  | failed why => exact ⟨fun n => Readers.failed n why, ref⟩
  | reject => exact ⟨True.intro, ref⟩
  | @answer i h s q v owns use seen =>
    have pin : x.holds s := .inl (Readers.Has.holds owns)
    have result := (ok.read laws pin).2.1 q v
    exact ⟨⟨s, ref.guard owns, (result.mp seen).2⟩, ref⟩
  | attach parent k atI _ _ _ =>
    have next := Readers.attached ok.readers atI k
    exact ⟨⟨_, ref.active _ _ atI⟩, ref.retained next.2.2.2.1 (Nat.le_succ _)⟩
  | @owned i g parent action atI live kind seen =>
    have next := (Readers.delivered ok.readers atI action.output).2
    have pin : x.holds g.snap := .inl ⟨_, _, atI, rfl⟩
    have accurate := Take.accurate (s := g.snap) (x := x) (action := action)
      (ok.read laws pin).2.1 seen
    exact ⟨⟨_, ref.active _ _ atI, accurate⟩,
      ref.retained next.retained (next.next.symm ▸ Nat.le_add_right _ _)⟩
  | drop h atI _ =>
    have next := Readers.released ok.readers atI h
    exact ⟨⟨_, ref.active _ _ atI⟩, ref.retained next.2.2.1 (Nat.le_refl _)⟩
  | begin =>
    have new := Readers.installed ok.readers x.current.user
    refine ⟨ref.unused _ (Nat.le_refl _),
      ⟨ref.visible, ref.durable, ref.writer, ?_, ?_⟩⟩
    · intro i g atI
      change (if i = x.db.readers.next then some r.visible else r.born i) = _
      cases new.2.2.2.2.2.2 i g atI with
      | inl first =>
        rw [ite_eq_left first.1, first.2, ref.visible]
      | inr old =>
        rw [ite_eq_right old.1]
        exact ref.active _ _ old.2
    · intro i ge
      have gt : x.db.readers.next < i := ge
      change (if i = x.db.readers.next then some r.visible else r.born i) = _
      rw [ite_eq_right (Nat.ne_of_gt gt)]
      exact ref.unused i (Nat.le_of_lt gt)

theorem Reflects.idle (ref : Reflects a x r) (none : x.db.writer = Option.none) :
    r.pending = Option.none := by
  rw [← ref.writer, Log.fromWorld, none]
  rfl

theorem Reflects.busy (ref : Reflects a x r) {w : Draft M} (live : x.active w) :
    r.pending = some (w.version.user.data, a.table.lookup w.version.user.data) := by
  rw [← ref.writer, Log.fromWorld, show x.db.writer = some w from live]
  rfl

theorem Reflects.same (ref : Reflects a x r) (keep : SameWriter x y) :
    (Log.fromWorld a.table y).pending = r.pending := by
  cases active : x.db.writer with
  | none =>
    rw [ref.idle active, Log.fromWorld, keep.1 active]
    rfl
  | some w =>
    let ⟨v, after, eq⟩ := keep.2 w active
    rw [ref.busy (w := w) active, Log.fromWorld, show y.db.writer = some v from after]
    exact congrArg (fun s => some (s.data, a.table.lookup s.data)) eq

theorem Mutation.record {c : Change M} (op : Mutation a x c y) (laws : Laws a)
    (ok : Valid a x) (ref : Reflects a x r) :
    Log.agrees a r (.change c) ∧ Reflects a y (r.record a.table (.change c)) := by
  let ⟨stable, readers, w, before, correct, after⟩ := op.stable laws ok
  have lookup := Writers.edit_lookup a.table _ c correct
  refine ⟨⟨_, _, ref.busy before, correct, lookup⟩, ref.fixed readers rfl ?_ ?_ ?_⟩
  · rw [World.current, stable.2.2]
    exact ref.visible
  · rw [World.base, stable.2.2]
    exact ref.durable
  · change y.db.writer.map _ = r.pending.map _
    rw [ref.busy before, show y.db.writer = some (Writers.advance w c) from after]
    exact congrArg (fun f => some (c.data, f)) (funext lookup)

end MVCC.Isolation
