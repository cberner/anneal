-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryWrittenSpec
import EntryGate
import EntryAt
import EntryFast
import EntryCopy
import EntryEdge
import EntrySingleton
import EntryFeed
import EntryBatch
import EntryDual
import BatchFit
import CascadeEdit

namespace Direct.AtLeaf
open Spec Dispatch TreeFlow PageLog TreeFlow.Grow TreeFlow.Cascade
open TreeFlow.LeafCall

variable {t : Tip} {d : Directory} {s : Store}

private theorem span (facts : Safe t.a t.old) (hit : t.found = true)
    (same : t.kv.2.length = t.a.v.length) :
    lo t.a t.x.i ≤ hi t.a t.x.i ∧ hi t.a t.x.i ≤ t.a.page.length ∧
    t.a.v.length = hi t.a t.x.i - lo t.a t.x.i := by
  have index : t.old[t.x.i]? = some (t.kv.1, t.kv.2) := by
    rw [Tip.hit hit]
    exact atIndex
  have len := (entry facts.2.1 index).2
  have bound := (facts.2.1.values.field t.x.i
    (by rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp index).1)).bound
  have top : LeafEdit.valueAt t.a.c t.a.page (t.x.i + 1) ≤ t.a.page.length := by
    unfold LeafEdit.valueAt LeafEdit.keyAt
    rw [show LeafEdit.count t.a.page = _ from facts.2.2.1]
    exact bound
  rw [lo, hi, lo, len, Nat.add_sub_cancel_left]
  exact ⟨Nat.le_add_right _ _, len ▸ top, same.symm⟩

private theorem refilled (b : Bool) (facts : Safe t.a t.old)
    (strict : t.found = true → t.x.i < n t.a) (why : t.rebuild) :
    Refilled b t := by
  have no : ¬t.x.Append t.a := by
    cases yes : t.found with
    | false => exact why.2.2.2 yes
    | true => exact fun edge => Nat.ne_of_lt (strict yes) edge.2.1
  have len : Rebuild.advance t.x + t.r.length = n t.a :=
    Rebuild.countRows (x := t.x) (kv := t.kv) (l := t.l) (r := t.r) facts rfl
  exact ⟨AtLeaf.slow b why.2.1, proceed b t.a t.x t.kv why.2.2.1,
    AtLeaf.build b facts.1 no, filled b t.l t.r facts.1 rfl len⟩

theorem editsWith (prior : Data) (b : Bool) (law : LeafCall.Law) {r rs}
    (base : t.Start d s) (op : t.Open d s) (choice : t.Choice d r rs) :
    Path.Leaf b t.a t.x.i t.found t.right ∧ EditsWith prior b t s r rs := by
  obtain ⟨facts, _, strict, _, permitted⟩ := Tip.checks law base op
  refine ⟨Path.leaf b _ _ _ _ facts.2.1.header.kind, ?_⟩
  cases choice with
  | fast ordinary ok =>
    obtain ⟨_, out, effect, _⟩ := permitted ordinary ok
    exact .fast ordinary (AtLeaf.fast b ok) out effect (edited prior b _ _ _ _)
  | copy hit no same g space =>
    exact .copy hit (AtLeaf.slow b no) g
      (AtLeaf.copied prior b _ _ _ _ _ hit same space.2 (span facts hit same))
  | large miss early g _ k _ =>
    unfold Tip.Start at base
    rw [Tip.absent miss] at base
    obtain ⟨kv, eq, _⟩ :=
      (law.1 t.a d s t.l t.r t.own t.right base op.gap).2.2.1 early
    exact .large miss early g k kv ((Tip.absent miss).trans eq)
      (largePage b _ _ _ _ _ _)
  | append miss ordinary no edge g _ k _ =>
    have denied := AtLeaf.slow b no
    have trueEdge := atEnd b facts.1 edge
    have diff : t.x.found = true → t.kv.2.length ≠ t.a.v.length := by
      intro eq
      change t.found = true at eq
      rw [miss] at eq
      contradiction
    unfold Tip.Start at base
    rw [Tip.absent miss] at base
    unfold Tip.x at no edge
    rw [miss] at no edge
    have good := (law.1 t.a d s t.l t.r t.own t.right base op.gap).2.2.2
      (ordinary miss)
    obtain ⟨_, kv, existsLast, _⟩ := ((good.2 no).1 edge)
    have last : t.old.getLast? = some kv := by
      rw [Tip.absent miss]
      exact existsLast
    exact .append miss ordinary denied (proceed b _ _ _ diff) trueEdge
      g k kv last (appended b _ _ _ _ _ _)
  | single why fit g _ =>
    exact .single why.1 (refilled b facts strict why) g
      (whole b _ _ _ _ fit) (AtLeaf.single prior b _ _ _ _)
  | both why big g h _ _ k _ =>
    exact .both why.1 (refilled b facts strict why) g h k
      (halves b _ _ _ _ _ _ big) (both prior b _ _ _ _ _ _ _)

theorem edits (b : Bool) (law : LeafCall.Law) {r rs}
    (base : t.Start d s) (op : t.Open d s) (choice : t.Choice d r rs) :
    Path.Leaf b t.a t.x.i t.found t.right ∧ Edits b t s r rs :=
  editsWith (guard 11) b law base op choice

end Direct.AtLeaf
