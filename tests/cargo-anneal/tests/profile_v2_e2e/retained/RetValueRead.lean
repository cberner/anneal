-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetValuePred

@[expose] public section

namespace Removals.ValueEnd

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

open Search (Width Fits widthTy widthPlace optWidth unit sizeOp payloadWidth asWidth)

variable {s : StateTb} {p : ValueArgs} {w n j : Nat} {t : TbTagVal}

/-- Read the cached pair count directly through the accessor. Its two
uses here have different destination slots but the same base field. -/
theorem readCount (header : Header s.mem p.v n) (shared : Shared s accessorStruct p.v p.t)
    (d : Nat) (rest : List LocalSlot) (tags : List TbTagVal) :
    let ls := [unset,live p.v] ++ rest
    let ts := [TbTagVal.none,p.t] ++ tags
    ∃ u, evalRvalueTb {} (some d) valueEndBody.locals ls ts s unsigned (.use (.copy countPlace)) [] =
        .ok (usize n,.none,ls,ts,u) ∧ Stable s u := by
  let ⟨aid,off,a,arg,count⟩ := header.count
  rw [arg] at shared ⊢
  let ls := [unset,live (argument aid off)] ++ rest
  let ts := [TbTagVal.none,p.t] ++ tags
  have field : Field s.mem aid off 6 8 unsigned (usize n) :=
    ⟨rfl,Nat.le_refl _,a,count.baseOk,count.limit,count.decoded,count.plain⟩
  let ⟨u,copied,keep⟩ := field.copy shared ls ts
  have op : evalOperandToSlotTb valueEndBody.locals ls ts s (.copy countPlace) =
      .ok (unsigned,some (usize n),.none,ls,ts,u) := copied
  refine ⟨u,?_,keep⟩
  dsimp only [evalRvalueTb]
  rw [op]
  rfl

theorem readFixed [UnitEntry] (header : Header s.mem p.v n) (shared : Shared s accessorStruct p.v p.t)
    (w : Nat) (t : TbTagVal) :
    ∃ u, Steps selected (numPc p w s 12 unset t) (numPc p w u 13 (word n) t) ∧ Stable s u := by
  let st := numPc p w s 12 unset t
  have same : Stable s st := overlay _ _
  let ls := countAgain p w (live p.v) unset unset unset unset
  let ts := held p t
  let ⟨u,rhs,keep⟩ := readCount (p := p) (header.keep same.toPreserve)
    (shared.keep same.toPreserve) 19 (ls.drop 2) (ts.drop 2)
  have fit : Fits n := Nat.lt_of_le_of_lt header.fit (by decide)
  refine ⟨u, Steps.one ?_,same.trans keep⟩
  exact statement (body := valueEndBody) rfl rfl rfl rfl
    (assign (s' := u) rfl rfl rhs (write_local fit.valid rfl rfl rfl) rfl)

end Removals.ValueEnd
