-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TreeLeaves
import CascadeEdit
import BatchFit

namespace TreeEdit
open Spec PageLog TreeFlow TreeFlow.Cascade TreeFlow.Grow

variable {t : Tip} {pick : Separator} {d : Directory} {s : Store}
  {pins : List Page} {r : Result} {rs : List Request}
  {k : Bytes} {g : Rebuild.Grant}

private theorem fast (d : Directory) (hit : t.found = true → t.kv.1 = t.a.k) :
    final d [⟨t.a.p, t.edit⟩] t.a.p = some (.leaf t.rows) := by
  rw [final, final, PageLog.advance, here]
  unfold Tip.edit
  cases h : t.found with
  | false => rfl
  | true =>
    dsimp only [ite_true, expected]
    rw [hit h]
    rfl

-- Both shortcuts keep the old page and create a singleton. A large
-- existing item can land on either side. An append is always on the right.
private theorem edge (tr : Transitive t.a.c) (sep : Separates t.a.c pick)
    (base : t.Start d s) (hold : Reserved d pins) (off : t.a.p ∉ pins)
    (miss : t.found = false) (fit : Rebuild.Fit t.a.c t.rows)
    (fresh : Fresh d g.p)
    (last : t.l.length ≠ 0 → t.r = [])
    (keys : TipKeys pick t (LeafCall.double t.a g.p k (decide (t.l.length = 0)))
      [singleton g.p g.buf t.a.k t.a.v]) :
    let u := LeafCall.double t.a g.p k (decide (t.l.length = 0))
    Forest t.a.c (final d [singleton g.p g.buf t.a.k t.a.v]) pins 0
      (returns u) (promoted u) t.rows := by
  have live := base.valid.1
  have old := (At.leaf (c := t.a.c) base.node off live).fresh
    (out := some (.leaf [(t.a.k, t.a.v)])) fresh
  have new := writeLeaf (c := t.a.c) (xs := [(t.a.k, t.a.v)])
    hold fresh (List.cons_ne_nil _ _)
  have key := (keys.2 k _ rfl).1 rfl
  have asc := fit.ordered
  dsimp only
  by_cases first : t.l.length = 0
  · rw [ite_eq_left first] at key
    have rows : t.rows = [(t.a.k, t.a.v)] ++ t.old := by
      rw [Tip.rows, Rebuild.update, Tip.absent miss, List.eq_nil_of_length_eq_zero first]
      rfl
    rw [rows] at asc ⊢
    rw [decide_eq_true first]
    exact new.pair old (key.between tr sep asc (List.cons_ne_nil _ _) live)
  · rw [ite_eq_right first] at key
    have rows : t.rows = t.old ++ [(t.a.k, t.a.v)] := by
      rw [Tip.rows, Rebuild.update, Tip.absent miss, last first, List.append_nil]
    rw [rows] at asc ⊢
    rw [decide_eq_false first]
    exact old.pair new (key.between tr sep asc live (List.cons_ne_nil _ _))

theorem putLeaf (limits : FillBounds.Runs) (tr : Transitive t.a.c)
    (sep : Separates t.a.c pick) (hold : Reserved d pins) (off : t.a.p ∉ pins)
    (base : t.Start d s) (op : t.Open d s) (safe : LeafCall.Safe t.a t.old)
    (choice : t.Choice d r rs) (keys : TipKeys pick t r rs) :
    Forest t.a.c (final d rs) pins 0 (returns r) (promoted r) t.rows := by
  have fit : Rebuild.Fit t.a.c t.rows :=
    Rebuild.fit (x := t.x) (kv := t.kv) base op.pairs op.gap
  have reserved := hold.cons (Tip.Start.held base)
  cases choice with
  | fast _ _ =>
    exact (At.leaf (c := t.a.c) (fast d keys.1) off fit.nonempty).single
  | copy hit _ _ g space =>
    have eq : expected (t.patch g.p).op = some (.leaf t.rows) := by
      unfold Tip.patch expected
      rw [keys.1 hit]
      rfl
    have tree := (writeLeaf (c := t.a.c) reserved space.1.1 fit.nonempty).single
    change Forest _ (put (put d g.p (expected (t.patch g.p).op)) t.a.p none) _ _ _ _ _
    rw [eq]
    exact tree.unpin
  | single _ _ g space =>
    exact (writeLeaf (c := t.a.c) reserved space.1.1 fit.nonempty).single.unpin
  | both _ split g j one two k _ =>
    have key := (keys.2 k _ rfl).2 rfl
    exact (splitLeaf (g := g) (j := j) limits tr sep reserved fit.ordered
      split.1 fit.count one.1.1 two.1.1 key).unpin
  | large miss early g space k _ =>
    apply edge (g := g) tr sep base hold off miss fit space.1 _ keys
    intro first
    have size := (safe.2.2.2.2.mp early).1
    rw [Tip.absent miss, List.length_append] at size
    exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero
      (Nat.le_of_add_le_add_left (Nat.le_trans (Nat.le_of_eq size)
        (Nat.pos_of_ne_zero first))))
  | append miss _ _ after g space k _ =>
    have eq : t.l.length = t.old.length := after.2.1.trans safe.2.2.1
    have first : t.l.length ≠ 0 := fun zero =>
      base.valid.1 (List.eq_nil_of_length_eq_zero (eq.symm.trans zero))
    have last : t.r = [] := by
      rw [Tip.absent miss, List.length_append] at eq
      exact List.eq_nil_of_length_eq_zero (Nat.add_left_cancel eq.symm)
    have flag : decide (t.l.length = 0) = false := decide_eq_false first
    rw [← flag] at keys ⊢
    exact edge (g := g) tr sep base hold off miss fit space.1 (fun _ => last) keys

end TreeEdit
