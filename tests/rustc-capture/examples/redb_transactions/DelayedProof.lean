-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Delayed
import BoundaryProof
import EditCodeProof

namespace MVCC.Isolation.Delayed
open Reclaim

variable {M : Type} {a : Api M} {x y : World M} {p : Nat} {es : List (Event M)}

theorem Untouched.trans {z} (old : Untouched p x y) (next : Untouched p y z) :
    Untouched p x z :=
  ⟨old.1.trans next.1, fun h => next.2 (old.2 h)⟩

theorem Interval.kept (path : Interval a p x es y) (laws : Laws a) (ok : Valid a x)
    {w : Draft M} (active : x.active w) :
    History a x es y ∧ Valid a y ∧ Untouched p x y ∧
      ∃ v, y.active v ∧ v.version.user.id = w.version.user.id ∧
        v.version.user.data = w.version.user.data := by
  induction path with
  | nil => exact ⟨.nil, ok, ⟨rfl, fun h => h⟩, w, active, rfl, rfl⟩
  | read _ op ih =>
    let ⟨run, valid, frame, v, live, id, data⟩ := ih
    refine ⟨run.snoc (.read op), (op.stable valid).1.1, ?_, v, ?_, id, data⟩
    · cases op <;> exact frame
    · cases op <;> exact live
  | admin _ job other ih =>
    let ⟨run, valid, frame, v, live, id, data⟩ := ih
    let ⟨done, _, same⟩ := job.stable laws valid
    let ⟨u, active, eq⟩ := same.2 v live
    exact ⟨run.snoc (.admin job), done.1, frame.trans other, u, active,
      (congrArg Snapshot.id eq).trans id, (congrArg Snapshot.data eq).trans data⟩
  | sibling _ edit other same ih =>
    let ⟨run, valid, frame, v, live, id, data⟩ := ih
    let ⟨done, _, u, started, _, held⟩ := edit.stable laws valid
    have eq : u = v := Option.some.inj (Eq.trans (Eq.symm started) live)
    subst u
    exact ⟨run.snoc (.change edit), done.1, frame.trans other, _, held,
      id, (same _ live).trans data⟩

theorem release {w : Draft M} (path : History a x es y) (laws : Laws a)
    (ok : Valid a y) (active : y.active w)
    (test : y.work.ledger.uncommitted a.config.hash p = some true) :
    Release a x es y p w := by
  intro raw len j k old directory table system m found effect c z
  have steps : Actions a.config none y.work j := .snoc .nil (.write p raw test len)
  have op : Mutation a y c z :=
    .update k none (some old) directory table m system active steps found effect
  let ⟨valid, _, kept⟩ := op.stable laws ok
  refine ⟨path.snoc (.change op), valid, kept, ?_⟩
  intro s h
  exact ((steps.effect ok.sound).2.2 _ True.intro (protectedView ok h).1.image).2.2.2

theorem law : Law := by
  refine ⟨EditCode.delete, ?_⟩
  intro M a x es y w p laws ok active gate path
  let ⟨run, valid, same, v, live, id, data⟩ := path.kept laws ok active
  have own := (Gates.decisions (ok.sound.cow ok.current.backed.image)
    p .remove true).1.mp gate
  have member := same.2 own.1
  have test : y.work.ledger.uncommitted a.config.hash p = some true :=
    ((valid.sound.cow valid.current.backed.image).owns p).mpr member
  refine ⟨run, same.1.symm, ?_, v, live, id, data, release run laws valid live test⟩
  intro s pin scope
  refine ⟨(valid.sound.cow (protectedView valid pin).1.image).exclusive test, ?_⟩
  intro key
  have hit : y.work.heap.ledger.uncommitted scope.hash p = some true := test
  rw [Gates.remove, hit, Option.bind_some, Gates.retirement]
  rfl

end MVCC.Isolation.Delayed
