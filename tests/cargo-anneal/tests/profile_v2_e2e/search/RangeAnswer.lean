-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RangeUnpack

@[expose] public section

namespace Removals.ValueRange
open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold
open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader
open Search (Fits)
open Removals.ValueEnd (flow flowTy flowValid tryWord)

variable {x y : Nat} {s : StateTb} {ls ls' : List LocalSlot}
  {ts ts' : List TbTagVal}

abbrev pair (x y : Nat) := Val.tuple [usize x,usize y]
abbrev pairTag := TbTagVal.seq [.none,.none]

theorem pair_check (fx : Fits x) (fy : Fits y) : checkValV2 (pair x y) ty_35 = true := by
  change (checkValV2 (usize x) unsigned && (checkValV2 (usize y) unsigned && true)) = true
  rw [fx.valid,fy.valid]
  rfl

theorem result_check (fx : Fits x) (fy : Fits y) : checkValV2 (result x y) ty_38 = true := by
  change (checkValV2 (pair x y) ty_35 && true) = true
  rw [pair_check fx fy]
  rfl

theorem make_pair {args : List Operand} (fx : Fits x) (fy : Fits y)
    (eval : evalArgOperandsTb body_17.locals ls ts s args =
      .ok ([(unsigned,usize x),(unsigned,usize y)],[.none,.none],ls',ts',s)) :
    evalRvalueTb {} (some 3) body_17.locals ls ts s ty_35 (.aggregateStruct ty_35 args) [] =
      .ok (pair x y,pairTag,ls',ts',s) := by
  have valid : checkValV2List [usize x,usize y] [unsigned,unsigned] = true := pair_check fx fy
  dsimp only [evalRvalueTb]
  rw [eval]
  change (if !checkValV2List [usize x,usize y] [unsigned,unsigned] then
    Except.error FaultKind.unsupported else Except.ok (pair x y,pairTag,ls',ts',s)) = _
  rw [valid]
  rfl

theorem make_result (fx : Fits x) (fy : Fits y)
    (eval : evalRvalueTb {} (some 0) body_17.locals ls ts s ty_38
      (.aggregateAdtEnum ty_38 1 [.move (localPlace 3)]) [] =
        if !true || !(checkValV2 (pair x y) ty_35 && true) then Except.error FaultKind.unsupported
        else .ok (result x y,tag,ls',ts',s)) :
    evalRvalueTb {} (some 0) body_17.locals ls ts s ty_38
      (.aggregateAdtEnum ty_38 1 [.move (localPlace 3)]) [] =
        .ok (result x y,tag,ls',ts',s) := by
  rw [eval,pair_check fx fy]
  rfl

abbrev returned (p : ValueArgs) (s : StateTb) (x y : Nat) (b i : Nat)
    (z : LocalSlot) (l r : LocalSlot) :=
  p.k.atPc s rangeId b i
    ([live (result x y),live p.v,word p.i,z] ++
      row dead l dead dead dead dead ++ row dead r dead dead dead dead)
    ([tag,p.t] ++ List.replicate 22 .none)

abbrev output (p : ValueArgs) (s : StateTb) (x y : Nat) :=
  returned p s x y 13 0 dead dead dead

variable [UnitEntry]

theorem pack (p : ValueArgs) (s : StateTb) (fx : Fits x) (fy : Fits y) :
    Steps selected (finish p s true x y)
      (returned p s x y 9 8 unset (live (flow x)) (live (flow y))) := by
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (make_pair fx fy rfl) (pair_check fx fy) rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  exact Steps.one (assignAt rfl rfl rfl rfl rfl rfl
    (make_result fx fy rfl) (result_check fx fy) rfl rfl rfl rfl)

theorem finish_body (p : ValueArgs) (s : StateTb) (fx : Fits x) (fy : Fits y) :
    Steps selected (finish p s true x y) (output p s x y) :=
  (pack p s fx fy).thenDo (Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.one rfl))))

theorem range_body (p : ValueArgs) {fmt : Layout} {raw : Bytes} {n : Nat}
    {pos : Nat → Option Nat} (reader : Positions false fmt raw n pos)
    (page : Page s p.v fmt raw n) (below : Below s.nextFrameId s.tbState.frames)
    (bound : p.i < n) (left : pos p.i = some x) (right : pos (p.i+1) = some y)
    (le : x ≤ y) (inside : y ≤ raw.length) (base : Shared s accessorStruct p.v p.t) :
    ∃ u, Steps selected (input p s) (output p u x y) ∧ Stable s u := by
  let ⟨u,low,keep⟩ := read (x := 0) p (reader false) page below bound left
    (Nat.le_trans le inside) base
  let ⟨z,high,more⟩ := read (x := x) p (reader true) (page.keep keep.toPreserve)
    (stillBelow keep below) bound right inside (base.keep keep.toPreserve)
  have fy : Fits y := Nat.lt_of_le_of_lt inside page.table.size
  have fx : Fits x := Nat.lt_of_le_of_lt le fy
  exact ⟨z,(first p s).thenDo (low.thenDo ((second p u x).thenDo
    (high.thenDo (finish_body p z fx fy)))),keep.trans more⟩

end Removals.ValueRange
