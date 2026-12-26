-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetValueCount

@[expose] public section

namespace Removals.ValueEnd

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

open Search (Width Fits widthTy widthPlace optWidth unit sizeOp payloadWidth asWidth)

variable {p : ValueArgs} {s : StateTb} {aid : Nat} {off : UInt64} {w : Option Nat}

abbrev beforeTag (p : ValueArgs) (s : StateTb) :=
  p.k.atPc s valueEndId 3 4 (tagSlots p unset) (flags p)

abbrev atSwitch (p : ValueArgs) (s : StateTb) (w : Option Nat) :=
  p.k.atPc s valueEndId 3 5 (tagSlots p (live (Search.disc w))) (flags p)

abbrev arm (p : ValueArgs) (s : StateTb) (w : Option Nat) :=
  p.k.atPc s valueEndId (if w.isSome then 4 else 19) 0 (tagSlots p unset) (flags p)

theorem mentionField [UnitEntry] (field : Field s.mem aid off 2 16 widthTy (optWidth w))
    (arg : p.v = argument aid off) :
    Steps selected (mention p s) (beforeTag p s) := by
  have loaded : readPlaceV2 valueEndBody.locals (tagSlots p unset) s.mem false (widthPlace 2) =
      .ok (widthTy,some (optWidth w),tagSlots p unset,s.mem) := by
    unfold tagSlots head
    rw [arg]
    exact field.read _
  refine Steps.one (statement (body := valueEndBody) rfl rfl rfl rfl ?_)
  change (match (match readPlaceV2 valueEndBody.locals (tagSlots p unset) s.mem false (widthPlace 2) with
    | .error k => Except.error k
    | .ok (ty,_,_,_) => .ok ty) with
    | .error k => (StepResult.fault k : StepResult StateTb TerminalOut)
    | .ok ty => match placeMentionZstDerefV2 (widthPlace 2) ty with
      | true => .fault .unsupported
      | false => .step (beforeTag p s)) = _
  rw [loaded]
  rfl

theorem readTag (h : Width s.mem aid off 2 w) (arg : p.v = argument aid off)
    (shared : Shared s accessorStruct p.v p.t) :
    ∃ u, evalRvalueTb {} (some 8) valueEndBody.locals (tagSlots p unset) (flags p) s (.int .isize true)
      (.discriminant (widthPlace 2)) [] =
        .ok (Search.disc w,.none,tagSlots p unset,flags p,u) ∧ Stable s u := by
  rw [arg] at shared
  let ⟨u,discr,keep⟩ := Search.discr_read_at h shared
  let ⟨a,base,small,_⟩ := h.backing
  have fit := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 16)
    (Nat.le_trans h.bound base.bound)) small
  refine ⟨u,?_,keep⟩
  have slot : Trusted.MirSemantics.getElem? (tagSlots p unset) 1 =
      some (live (argument aid off)) := by rw [← arg]; rfl
  dsimp only [evalRvalueTb,widthPlace]
  rw [show Trusted.MirSemantics.getElem? valueEndBody.locals 1 = some accessor from rfl, slot]
  dsimp only [live, accessor]
  rw [show Trusted.MirSemantics.getElem? (flags p) 1 = some p.t from rfl]
  dsimp only [Option.getD, readSlotValTb, tbTouchIndexProjs, resolveIndexProjsV2, consResolvedProjV2]
  rw [show layoutOfTyV2 leaf = some ⟨56,3⟩ from rfl]
  dsimp only [argument]
  rw [show projectMemoryPlaceTb s aid (tbExtractPtrTag? p.t) off.toNat leaf []
    [.field 2 widthTy] = .ok (widthTy,startByte off 2,s) from rfl]
  dsimp only
  rw [show layoutOfTyV2 widthTy = some ⟨16,3⟩ from rfl]
  have inside : isInBounds a off.toNat 56 = true := nat_ble_true base.bound
  rw [base.find]
  dsimp only
  rw [base.aligned,base.live,inside,nat_blt_true fit,discr]
  rfl

theorem select [UnitEntry] {fmt : Layout} {raw : Bytes} {n : Nat} (p : ValueArgs)
    (page : Page s p.v fmt raw n) (shared : Shared s accessorStruct p.v p.t)
    (below : Below s.nextFrameId s.tbState.frames) (index : p.i < n) :
    ∃ u, Steps selected (input p s) (arm p u fmt.valueWidth) ∧ Stable s u := by
  let ⟨z, first, prior⟩ := inBounds p page.header shared below index
  let ⟨id,offset,_,_,_,_,arg,_,field,_⟩ := (page.keep prior.toPreserve).fields
  let st := beforeTag p z
  have current : Stable z st := overlay _ _
  let ⟨u, rhs, keep⟩ := readTag (s := st) (p := p) (asWidth field) arg
    (shared.keep (prior.trans current).toPreserve)
  have step : Steps selected st (atSwitch p u fmt.valueWidth) :=
    Steps.one (statement (body := valueEndBody) rfl rfl rfl rfl (assign (s' := u) rfl rfl rhs
      (write_local (Search.disc_valid fmt.valueWidth) rfl rfl rfl) rfl))
  have jump : Steps selected (atSwitch p u fmt.valueWidth) (arm p u fmt.valueWidth) :=
    Steps.one (Search.eval_switch (bits := BitVec.ofNat 128 (Search.flagWord fmt.valueWidth))
      rfl rfl rfl rfl rfl rfl rfl (Search.tag_branch_at 19 fmt.valueWidth))
  exact ⟨u, first.thenDo ((mentionField field arg).thenDo (step.thenDo jump)),
    (prior.trans current).trans keep⟩

end Removals.ValueEnd
