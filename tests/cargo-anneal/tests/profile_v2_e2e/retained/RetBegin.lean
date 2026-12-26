-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetEnd

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

abbrev Pair.startSlots (p : Pair) (x : Nat) (b bs y arg : LocalSlot) :=
  p.columnSlots unset dead dead dead (word x) dead dead dead dead unset b bs y arg dead dead unset

abbrev Pair.startPc (p : Pair) (key : Bool) (s : StateTb) (i x : Nat)
    (b bs y arg : LocalSlot) (t : TbTagVal) :=
  p.k.atPc s (columnId key) 5 i (p.startSlots x b bs y arg) (p.columnTags .none .none .none t)

abbrev Pair.askStart (p : Pair) (key : Bool) (s : StateTb) (x : Nat) (t : TbTagVal) :=
  p.startPc key s 7 x unset unset (live p.v) (word p.i) t

theorem prepareStart [UnitEntry] (p : Pair) (key : Bool) {s : StateTb} (x : Nat)
    (ref : Ref s accessorStruct p.v p.t) (fit : p.i < Retained.limit) :
    ∃ u t, Steps selected (p.gotEnd key s x) (p.askStart key u x t) ∧
      Stable s u ∧ Ref u accessorStruct p.v t := by
  let pc := fun u i => p.startPc key u i x unset unset
  have before : Steps selected (p.gotEnd key s x) (pc s 4 unset dead .none) := by
    cases key <;> exact Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.one rfl)))
  have lent : ∃ u t, Steps selected (pc s 4 unset dead .none) (pc u 5 (live p.v) dead t) ∧
      Stable s u ∧ Ref u accessorStruct p.v t := by
    cases key <;> exact borrow (src := 1) (dst := 16)
      (ts' := p.columnTags .none .none .none) ref
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u, t, run, keep, loan⟩ := lent
  refine ⟨u, t, before.thenDo (run.thenDo ?_), keep, loan⟩
  cases key <;> exact Steps.move rfl (Steps.one
    (assignAt rfl rfl rfl rfl rfl rfl rfl (valid fit) rfl rfl rfl rfl))

abbrev Pair.startRead (p : Pair) (key : Bool) (s : StateTb) (i x y : Nat)
    (loan arg : LocalSlot) :=
  p.k.atPc s (columnId key) 6 i (p.startSlots x unset (live (optionWord y)) loan arg)
    (p.columnTags .none .none someTag .none)

abbrev Pair.gotStart (p : Pair) (key : Bool) (s : StateTb) (x y : Nat) :=
  p.k.atPc s (columnId key) 7 0 (p.startSlots x (word y) unset dead dead) (Removals.columnTags p.t)

theorem readStart [UnitEntry] {p : Pair} {s : StateTb} {t : TbTagVal} {n x y : Nat} {key : Bool}
    {fmt : Layout} {raw : Bytes} {pos : Nat → Option Nat}
    (contract : Positions key fmt raw n pos)
    (page : Page s p.v fmt raw n) (below : Below s.nextFrameId s.tbState.frames)
    (index : p.i < n) (fit : raw.length < Retained.limit)
    (measure : pos p.i = some y) (le : y ≤ raw.length)
    (loan : Ref s accessorStruct p.v t) :
    ∃ z, Steps selected (p.askStart key s x t) (p.gotStart key z x y) ∧ Stable s z := by
  let src := p.askStart key s x t
  have view : Stable s src := overlay _ _
  have ran : ∃ z, Steps selected src (p.startRead key z 0 x y unset unset) ∧ Stable src z := by
    exact getterCall (outer := p.k) (owner := columnId key) (tys := (columnBody key).locals)
      (src := 5) (ix := 7) (dst := 15) (target := 6)
      (ls := p.startSlots x unset unset unset unset) (ts := Removals.columnTags p.t)
      false (contract false) (page.keep view.toPreserve) below index fit measure le
      (loan.live.keep view.toPreserve) (by cases key <;> rfl) (fun _ => by cases key <;> rfl)
      rfl rfl rfl (fun _ _ _ => by cases key <;> rfl)
  let ⟨z, done, final⟩ := ran
  let st := p.startRead key z 2 x y dead dead
  have retire : Steps selected (p.startRead key z 0 x y unset unset) st := by
    cases key <;> exact Steps.move rfl (Steps.one rfl)
  have small := Nat.lt_of_le_of_lt le fit
  have take : Steps selected st (p.gotStart key st x y) := by
    cases key <;> exact Steps.one (eval_core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (unwrap _ _ small) (write_at (valid small) rfl rfl rfl rfl))
  exact ⟨z, done.thenDo (retire.thenDo take), view.trans final⟩

end Removals
