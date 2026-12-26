-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetValueTag

@[expose] public section

namespace Removals.ValueEnd

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

open Search (Width Fits widthTy widthPlace optWidth unit sizeOp payloadWidth asWidth)

variable {s : StateTb} {p : ValueArgs} {n w : Nat} {fmt : Layout} {raw : Bytes}

abbrev atWidth (p : ValueArgs) (d : LocalSlot) :=
  head p ++ [unit,unset,d,unset] ++ List.replicate 9 dead ++ mathSlots

abbrev widthReq (p : ValueArgs) : Search.WidthRead :=
  ⟨true,valueEndBody.locals.drop 2,(atWidth p unset).drop 2,(flags p).drop 2,p.t⟩

abbrev widthPc (p : ValueArgs) (s : StateTb) (i : Nat) (d : LocalSlot) :=
  p.k.atPc s valueEndId 4 i (atWidth p d) (flags p)

theorem fetch [UnitEntry] (page : Page s p.v fmt raw n) (shared : Shared s accessorStruct p.v p.t)
    (eq : fmt.valueWidth = some w) (fit : Fits w) :
    ∃ u, Steps selected (arm p s (some w)) (widthPc p u 2 (word w)) ∧ Stable s u := by
  let st := widthPc p s 1 unset
  have ready : Stable s st := overlay _ _
  let ⟨aid,off,_,_,_,_,arg,_,value,_⟩ := (page.keep ready.toPreserve).fields
  rw [eq] at value
  have loan := shared.keep ready.toPreserve
  rw [arg] at loan
  let ⟨u,op,keep⟩ := (widthReq p).copy (asWidth value) (payloadWidth value) loan
  rw [← arg] at op
  let ls := atWidth p unset
  have actual : evalOperandToSlotTb valueEndBody.locals ls (flags p) st (.copy (widthReq p).place) =
      .ok (unsigned,some (usize w),.none,ls,flags p,u) := op
  have rhs : evalRvalueTb {} (some 9) valueEndBody.locals ls (flags p) st unsigned
      (.use (.copy (widthReq p).place)) [] = .ok (usize w,.none,ls,flags p,u) := by
    dsimp only [evalRvalueTb]
    rw [actual]
    rfl
  refine ⟨u, Steps.thenDo (Steps.one (t := st) rfl) (Steps.one ?_), ready.trans keep⟩
  exact statement (body := valueEndBody) rfl rfl rfl rfl
    (assign (s' := u) rfl rfl rhs (write_local fit.valid rfl rfl rfl) rfl)

abbrev fixedHead (p : ValueArgs) (w : Nat) := head p ++ [unit,unset,word w,unset]

abbrev countAgain (p : ValueArgs) (w : Nat) (x j c m k : LocalSlot) :=
  fixedHead p w ++ [unset,unset,unset,unset,x,j,c,m,k] ++ mathSlots

abbrev held (p : ValueArgs) (t : TbTagVal) :=
  [TbTagVal.none,p.t] ++ List.replicate 13 .none ++ [t] ++ List.replicate 57 .none

abbrev numPc (p : ValueArgs) (w : Nat) (s : StateTb) (i : Nat) (c : LocalSlot) (t : TbTagVal) :=
  p.k.atPc s valueEndId 4 i (countAgain p w (live p.v) unset unset unset c) (held p t)

theorem countView [UnitEntry] (header : Header s.mem p.v n) (shared : Shared s accessorStruct p.v p.t)
    (w : Nat) :
    ∃ u t, Steps selected (widthPc p s 2 (word w)) (numPc p w u 12 unset t) ∧
      Stable s u ∧ Ref u accessorStruct p.v t := by
  let before := p.k.atPc s valueEndId 4 7 (countAgain p w unset dead dead dead dead) (flags p)
  have steps : Steps selected (widthPc p s 2 (word w)) before := by
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    exact Steps.move rfl (Steps.one rfl)
  let ls := countAgain p w (live p.v) dead dead dead dead
  have view : ∃ u t, Steps selected before (p.k.atPc u valueEndId 4 8 ls (held p t)) ∧
      Stable s u ∧ Ref u accessorStruct p.v t := by
    exact borrow (src := 1) (dst := 15) (ts' := held p) (header.ref shared)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u,t,push,keep,loan⟩ := view
  refine ⟨u,t,steps.thenDo (push.thenDo ?_),keep,loan⟩
  exact Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.one rfl)))

end Removals.ValueEnd
