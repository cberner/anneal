-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UpdateRetain
import UpdateRouting

namespace Update
open Spec TreeFlow TreeFlow.Grow TreeFlow.Cascade TreeEdit PageLog

variable {c : Config} {cmp : Compare} {d : Directory} {s : Store}
  {tip : Tip} {r : Result} {rs : List Request} {pick : Spec.Separator}

private theorem keyAt {xs : List Entry} {i : Nat} {q : Bytes}
    (atKey : (xs.map Prod.fst)[i]? = some q) :
    ∃ e, e ∈ xs ∧ e.1 = q := by
  rw [List.getElem?_map] at atKey
  cases e : xs[i]? with
  | none => rw [e] at atKey; cases atKey
  | some x =>
    rw [e] at atKey
    exact ⟨x, List.mem_of_getElem? e, Option.some.inj atKey⟩

private theorem gap {k l t} (order : KeyOrder c cmp)
    (split : LeafEdit.gap c l t k) :
    Spec.Located c ((l ++ t).map Prod.fst) k l.length false := by
  have high : ∀ j q, ((l ++ t).map Prod.fst)[j]? = some q →
      l.length ≤ j → c.lt k q := by
    intro j q atJ le
    have bound : (l.map Prod.fst).length ≤ j := by rw [List.length_map]; exact le
    rw [List.map_append, List.getElem?_append_right bound] at atJ
    obtain ⟨e, mem, rfl⟩ := keyAt atJ
    exact split.2 e mem
  refine ⟨?_, ⟨(fun bad => by cases bad), ?_⟩, ?_, fun j q h le => .inr (high j q h le)⟩
  · rw [List.length_map, List.length_append]
    exact Nat.le_add_right _ _
  · intro bad
    exact False.elim (MapProof.irrefl order k (high _ _ bad (Nat.le_refl _)))
  · intro j q atJ lt
    have bound : j < (l.map Prod.fst).length := by rw [List.length_map]; exact lt
    rw [List.map_append, List.getElem?_append_left bound] at atJ
    obtain ⟨e, mem, rfl⟩ := keyAt atJ
    exact split.1 e mem

theorem tipReturns (choice : tip.Choice d r rs) :
    r.inserted = guard 0 ∧ r.old = tip.x.prev := by
  cases choice with
  | large miss | append miss =>
    unfold Tip.x LeafCall.Slot.prev
    dsimp only
    rw [miss]
    exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩

def Prior (r : Result) (v : Option Bytes) :=
  r.inserted = guard 0 ∧ r.old = v.map (fun _ => guard 11)

theorem atTip (fixed : Bool) (order : KeyOrder c cmp)
    (leaf : LeafCall.Law) (pack : TreeFlow.Rebuild.Law)
    (input : RemovePath.Inputs c d s)
    (config : tip.a.c = c) (op : tip.Open d s)
    (choice : tip.Choice d r rs) (keys : TipKeys pick tip r rs) :
    let prior := lookup tip.a.k tip.old
    Prior r prior ∧ Path fixed c cmp d s tip.a.k prior
      (Replacement c tip.a.k tip.a.v) tip.a.p [tip.a.p] := by
  subst c
  obtain ⟨read, sorted⟩ := fields input.2.2 op.whereAt op.saved
  obtain ⟨i, hit, run, value⟩ :=
    (Point.routing fixed order).1 _ _ read sorted tip.a.k
  obtain ⟨inserted, previous⟩ := tipReturns choice
  have prev : r.old = if tip.found then some (guard 11) else none := previous
  cases found : tip.found with
  | false =>
    have loc := gap order op.gap
    rw [← Tip.absent found] at loc
    have index := unique order run.1 loc
    subst i
    have no : hit = false := by
      cases hit with
      | false => rfl
      | true => cases loc.2.1.mpr (run.1.2.1.mp rfl)
    subst hit
    rw [found] at prev
    dsimp only
    rw [value]
    exact ⟨⟨inserted, prev⟩, .stop op.whereAt op.saved read run
      ⟨rfl, fun _ bad => by cases bad⟩ (fun _ bad => by cases bad)⟩
  | true =>
    have actual : tip.old[tip.l.length]? = some (tip.a.k, tip.kv.2) := by
      rw [Tip.hit found, ← keys.1 found]
      exact TreeFlow.atIndex
    have atKey : (tip.old.map Prod.fst)[tip.l.length]? = some tip.a.k := by
      rw [List.getElem?_map, actual]
      rfl
    have index := Point.equality order run.1 _ atKey
    subst i
    have yes := run.1.2.1.mpr atKey
    subst hit
    have old : lookup tip.a.k tip.old = some tip.kv.2 := by
      rw [value, actual]
      rfl
    rw [found] at prev
    dsimp only
    rw [old]
    refine ⟨⟨inserted, prev⟩, .stop op.whereAt op.saved read run
      (bytes read actual) ?_⟩
    intro v same
    cases same
    exact replacement leaf pack ⟨input.1, input.2.1, input.2.2,
      op.whereAt, op.saved, op.input⟩ op choice found

end Update
