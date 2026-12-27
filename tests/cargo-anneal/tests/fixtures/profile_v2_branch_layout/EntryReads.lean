-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryReadsSpec
import EntryEdits

namespace Direct.Reads
open Spec Dispatch TreeFlow PageLog TreeEdit TreeFlow.Grow TreeFlow.Cascade
open TreeFlow.Rebuild (Grant)

variable {pick : Separator} {d : Directory} {s : Store}

theorem Leaf.checked {e : Leaf} {t : Tip} (hit : t.found = true → t.kv.1 = t.a.k)
    (ok : e.Allowed t pick d) :
    t.Choice d (e.apply t).1 (e.apply t).2 ∧
    TipKeys pick t (e.apply t).1 (e.apply t).2 := by
  cases e with
  | edit =>
    exact ⟨.fast ok.1 ok.2, hit, by intro k y eq; cases eq⟩
  | copy g =>
    obtain ⟨found, no, same, room⟩ := ok
    exact ⟨.copy found no same g room, hit, by intro k y eq; cases eq⟩
  | large g k =>
    obtain ⟨miss, big, room, key, between⟩ := ok
    refine ⟨.large miss big g room k key, hit, ?_⟩
    intro a y eq
    cases eq
    exact ⟨fun _ => between, by intro h; cases h⟩
  | append g k =>
    obtain ⟨miss, small, no, last, room, key, between⟩ := ok
    refine ⟨.append miss small no last g room k key, hit, ?_⟩
    intro a y eq
    cases eq
    exact ⟨fun _ => between, by intro h; cases h⟩
  | single g =>
    obtain ⟨need, small, room⟩ := ok
    exact ⟨.single need small g room, hit, by intro k y eq; cases eq⟩
  | split g h k =>
    obtain ⟨need, big, first, second, key, between⟩ := ok
    refine ⟨.both need big g h first second k key, hit, ?_⟩
    intro a y eq
    cases eq
    exact ⟨(by intro n; cases n), fun _ => between⟩

theorem BranchRead.checked {e : BranchRead} {l : Lift.Layer} {r : Result}
    (ok : e.Allowed l r d) :
    Return l r d (e.apply l r).1 (e.apply l r).2 ∧
      (e.apply l r).1.old = r.old ∧ (e.apply l r).1.inserted = r.inserted := by
  cases e with
  | keep => exact ⟨.same ok.1 ok.2, rfl, rfl⟩
  | patch => exact ⟨.inplace ok.1 ok.2, rfl, rfl⟩
  | copy g => exact ⟨.clone ok.1 ok.2.1 g ok.2.2, rfl, rfl⟩
  | single k y g =>
    exact ⟨.rebuild k y ok.1 (.single ok.2.1 g ok.2.2), rfl, rfl⟩
  | split k y g h =>
    exact ⟨.rebuild k y ok.1 (.split ok.2.1 g h ok.2.2.1 ok.2.2.2), rfl, rfl⟩

-- Derive the recursive relation and the particular leaf edit on the
-- same descent. Both guard values are carried unchanged up the stack.
theorem Path.checked (b : Bool) (pages : PageLog.Law) {w : Path}
    (input : RemovePath.Inputs w.up.a.c d s) (ok : w.Allowed pick d s) :
    Put pick d s w.up.a w.up.right w.up.r w.up.rs w.up.ids ∧
    w.tip.Open d s ∧ w.tip.a.k = w.up.a.k ∧ w.tip.a.v = w.up.a.v ∧
    w.up.r.old = w.base.1.old ∧ w.up.r.inserted = w.base.1.inserted ∧
    AtLeaf.Edits b w.tip s w.base.1 w.base.2 := by
  induction w with
  | leaf t e =>
    obtain ⟨op, hit, reply⟩ := ok
    obtain ⟨choice, keys⟩ := Leaf.checked hit reply
    have start : t.Start d s :=
      ⟨input.1, input.2.1, input.2.2, op.whereAt, op.saved, op.input⟩
    exact ⟨.tip t op choice keys, op, rfl, rfl, rfl, rfl,
      (AtLeaf.edits b (LeafCall.law pages) start op choice).2⟩
  | branch l e lower ih =>
    obtain ⟨op, slot, descent, src, right, apart, reply⟩ := ok
    have init : RemovePath.Inputs lower.up.a.c d s := by rw [src]; exact input
    obtain ⟨plan, tip, key, value, old, inserted, ran⟩ := ih init descent
    rw [src, right] at plan
    rw [src] at key value
    obtain ⟨action, keep, moved⟩ := BranchRead.checked reply
    exact ⟨.step l op slot plan apart action, tip, key, value, keep.trans old,
      moved.trans inserted, ran⟩

theorem Up.checked {c : Config} {u : Up} {g : Grant} (room : u.Space c g d) :
    Root c u.r (final d u.rs) (u.install g).1 (u.install g).2 := by
  unfold install
  cases other : u.r.sibling with
  | none => exact .keep other
  | some pair =>
    obtain ⟨k, y⟩ := pair
    exact .grow k y other g (room k y other)

end Direct.Reads
