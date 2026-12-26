-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetValueTest

@[expose] public section

namespace Removals.ValueEnd

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

open Search (Width Fits widthTy widthPlace optWidth unit sizeOp payloadWidth asWidth)

open Search (tableAt widthPtr)

abbrev scaled (p : ValueArgs) (s : StateTb) (n : Nat) :=
  stepsAt p s 26 3 (nextRow (tableAt p.i) ++ [unit,unset,dead,word (4*n),dead,dead,unset,unset])

theorem includeKeys [UnitEntry] (p : ValueArgs) (s : StateTb) {n : Nat}
    (num : Fits n) (fit : Fits (tableAt p.i + 4*n)) :
    Steps selected (extra p s 2 (word n)) (located p s (tableAt p.i + 4*n)) := by
  have four : Fits 4 := by unfold Fits; decide
  have prod : Fits (4*n) := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) fit
  have start : Fits (tableAt p.i) := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) fit
  have shift : Steps selected (extra p s 2 (word n)) (scaled p s n) := by
    refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
      (sizeOp (.inl rfl) rfl rfl (Fits.mul four num prod)) prod.pair rfl rfl rfl rfl) ?_
    refine Steps.move rfl ?_
    refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl prod.valid rfl rfl rfl rfl) ?_
    exact Steps.move rfl (Steps.one rfl)
  apply Steps.thenDo shift
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (Search.binary (.inr rfl) rfl rfl (Fits.add start prod fit)) fit.pair rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl fit.valid rfl rfl rfl rfl) ?_
  exact Steps.move rfl (Steps.move rfl (Steps.one rfl))

theorem locate [UnitEntry] (p : ValueArgs) {s : StateTb} {raw : Bytes} {fmt : Layout} {n : Nat}
    (page : Page s p.v fmt raw n) (shared : Shared s accessorStruct p.v p.t)
    (below : Below s.nextFrameId s.tbState.frames) (bound : p.i < n)
    (fit : Fits (offset p fmt n)) :
    ∃ z, Steps selected (arm p s none) (located p z (offset p fmt n)) ∧ Stable s z := by
  have size : Fits n := Nat.lt_of_le_of_lt page.header.fit (by decide)
  have initial := find_position p s (Nat.lt_trans bound size)
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) fit)
  let ⟨u,test,keep⟩ := testWidth (p := p) page shared below
  unfold offset at fit ⊢
  cases eq : fmt.keyWidth with
  | some w =>
    rw [eq] at test
    exact ⟨u,initial.thenDo (test.thenDo (skip p u w)),keep⟩
  | none =>
    rw [eq] at test fit
    let ⟨z,copy,final⟩ := countExtra (p := p) (page.header.keep keep.toPreserve)
      (shared.keep keep.toPreserve)
    exact ⟨z,initial.thenDo (test.thenDo (copy.thenDo (includeKeys p z size fit))),keep.trans final⟩

end Removals.ValueEnd
