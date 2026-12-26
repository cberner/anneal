-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetValueOffset

@[expose] public section

namespace Removals.ValueEnd

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

open Search (Width Fits widthTy widthPlace optWidth unit sizeOp payloadWidth asWidth)

open Search (tableAt widthPtr)

abbrev nextRow (x : Nat) := [word x,dead,dead,dead,unset,unset]

abbrev located (p : ValueArgs) (s : StateTb) (x : Nat) :=
  stepsAt p s 29 0 (nextRow x ++ [unit,unset,dead,dead,dead,dead,unset,unset])

abbrev extraSlots (p : ValueArgs) (count : LocalSlot) :=
  initialSlots p ++ nextRow (tableAt p.i) ++
    [unit,unset,dead,unset,word 4,count,unset,unset] ++ conversionSlots

abbrev extra (p : ValueArgs) (s : StateTb) (pc : Nat) (count : LocalSlot) :=
  p.k.atPc s valueEndId 25 pc (extraSlots p count) (flags p)

variable {s : StateTb} {p : ValueArgs} {raw : Bytes} {fmt : Layout} {n : Nat}

theorem testWidth [UnitEntry] (page : Page s p.v fmt raw n) (shared : Shared s accessorStruct p.v p.t)
    (below : Below s.nextFrameId s.tbState.frames) :
    ∃ z, Steps selected (testing p s) (wide p z fmt.keyWidth) ∧ Stable s z := by
  let st := testing p s
  let ls := marker p unit unset unset
  let ts := flags p
  have same : Stable s st := overlay _ _
  let ⟨aid,off,_,_,_,_,arg,field,_⟩ := (page.keep same.toPreserve).fields
  have base := shared.keep same.toPreserve
  rw [arg] at base
  let h := asWidth field
  let ⟨u,t,step,keep,loan⟩ := Width.project (branch := false) (locals := valueEndBody.locals)
    (s := st) (i := 1)
    (ls := ls) (ts := ts) h 45 base rfl rfl rfl (by rw [← arg]; rfl) rfl
  let next := checking p u (widthPtr aid off 0) t
  have enter : Steps selected st next := by
    exact Steps.one (statement (body := valueEndBody) rfl rfl rfl rfl
      (assign (s' := u) rfl rfl step (write_local rfl rfl rfl rfl) rfl))
  have ready : Stable u next := overlay _ _
  let prior := keep.trans ready
  have data : Width next.mem aid off 0 fmt.keyWidth := by rw [prior.mem]; exact h
  let ⟨z,exec,final⟩ := Width.core (s := next) data (loan.keep ready.toPreserve)
    (stillBelow (same.trans prior) below) 44
  refine ⟨z,enter.thenDo (Steps.one ?_),(same.trans prior).trans final⟩
  exact eval_core (s'' := z) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl exec (write_at rfl rfl rfl rfl rfl)

theorem skip [UnitEntry] (p : ValueArgs) (s : StateTb) (w : Nat) :
    Steps selected (wide p s (some w)) (located p s (tableAt p.i)) :=
  Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.one rfl)))

theorem countExtra [UnitEntry] (header : Header s.mem p.v n) (shared : Shared s accessorStruct p.v p.t) :
    ∃ u, Steps selected (wide p s none) (extra p u 2 (word n)) ∧ Stable s u := by
  let st := extra p s 1 unset
  have steps : Steps selected (wide p s none) st := by
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    exact Steps.move rfl (Steps.one rfl)
  have same : Stable s st := overlay _ _
  let ⟨u,rhs,keep⟩ := readCount (p := p) (header.keep same.toPreserve)
    (shared.keep same.toPreserve) 48 ((extraSlots p unset).drop 2) ((flags p).drop 2)
  have fit : Fits n := Nat.lt_of_le_of_lt header.fit (by decide)
  refine ⟨u,steps.thenDo (Steps.one ?_),same.trans keep⟩
  exact statement (body := valueEndBody) rfl rfl rfl rfl
    (assign (s' := u) rfl rfl rhs (write_local fit.valid rfl rfl rfl) rfl)

end Removals.ValueEnd
