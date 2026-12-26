-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetInclusive

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

abbrev Pair.endSlots (p : Pair) (a ae x arg : LocalSlot) :=
  p.columnSlots unset dead dead dead a ae x arg dead unset dead dead dead dead dead dead unset

abbrev Pair.endRead (p : Pair) (key : Bool) (s : StateTb) (i x : Nat) (loan arg : LocalSlot) :=
  p.k.atPc s (columnId key) 4 i (p.endSlots unset (live (optionWord x)) loan arg)
    (p.columnTags someTag .none .none .none)

abbrev Pair.gotEnd (p : Pair) (key : Bool) (s : StateTb) (x : Nat) :=
  p.k.atPc s (columnId key) 5 0 (p.endSlots (word x) unset dead dead) (Removals.columnTags p.t)

theorem readEnd [UnitEntry] {p : Pair} {s : StateTb} {t : TbTagVal} {n j x : Nat} {key : Bool}
    {fmt : Layout} {raw : Bytes} {pos : Nat → Option Nat}
    (contract : Positions key fmt raw n pos)
    (page : Page s p.v fmt raw n) (below : Below s.nextFrameId s.tbState.frames)
    (index : j < n) (fit : raw.length < Retained.limit)
    (measure : pos (j+1) = some x) (le : x ≤ raw.length)
    (loan : Ref s accessorStruct p.v t) :
    ∃ z, Steps selected (p.askEnd key s j t) (p.gotEnd key z x) ∧ Stable s z := by
  let src := p.askEnd key s j t
  have view : Stable s src := overlay _ _
  have ran : ∃ z, Steps selected src (p.endRead key z 0 x unset unset) ∧ Stable src z := by
    exact getterCall (outer := p.k) (owner := columnId key) (tys := (columnBody key).locals)
      (src := 3) (ix := 2) (dst := 9) (target := 4)
      (ls := p.endSlots unset unset unset unset) (ts := Removals.columnTags p.t)
      true (contract true) (page.keep view.toPreserve) below index fit measure le
      (loan.live.keep view.toPreserve) (by cases key <;> rfl) (fun _ => by cases key <;> rfl)
      rfl rfl rfl (fun _ _ _ => by cases key <;> rfl)
  let ⟨z, done, final⟩ := ran
  let st := p.endRead key z 2 x dead dead
  have retire : Steps selected (p.endRead key z 0 x unset unset) st := by
    cases key <;> exact Steps.move rfl (Steps.one rfl)
  have small := Nat.lt_of_le_of_lt le fit
  have take : Steps selected st (p.gotEnd key st x) := by
    cases key <;> exact Steps.one (eval_core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (unwrap _ _ small) (write_at (valid small) rfl rfl rfl rfl))
  exact ⟨z, done.thenDo (retire.thenDo take), view.trans final⟩

end Removals
