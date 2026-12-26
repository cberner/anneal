-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetMeasures
public import RetEdgeMath

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

abbrev Pair.columnSlots (p : Pair) (out u flag test a ae x arg copy tmp b bs y index m n diff
    : LocalSlot) :=
  [out,live p.v,word p.i,word p.j,u,flag,test,unset,a,ae,x,arg,copy,tmp,b,bs,y,index,m,n,diff]

abbrev Pair.columnTags (p : Pair) (ae x bs y : TbTagVal) :=
  [TbTagVal.none,p.t,.none,.none,.none,.none,.none,.none,.none,ae,x,.none,.none,.none,
    .none,bs,y,.none,.none,.none,.none]

abbrev Pair.testing (p : Pair) (key : Bool) (s : StateTb) (b i : Nat)
    (u flag test a ae x : LocalSlot) :=
  p.k.atPc s (columnId key) b i
    (p.columnSlots unset u flag test a ae x dead dead unset dead dead dead dead dead dead unset)
    (Removals.columnTags p.t)

abbrev Pair.endPc (p : Pair) (key : Bool) (s : StateTb) (b i : Nat)
    (x arg copy tmp : LocalSlot) (t : TbTagVal) :=
  p.k.atPc s (columnId key) b i
    (p.columnSlots unset dead dead dead unset unset x arg copy tmp dead dead dead dead dead dead unset)
    (p.columnTags .none t .none .none)

abbrev Pair.borrowEnd (p : Pair) (key : Bool) (s : StateTb) :=
  p.endPc key s 2 7 unset dead dead unset .none

abbrev Pair.askEnd (p : Pair) (key : Bool) (s : StateTb) (j : Nat) (t : TbTagVal) :=
  p.endPc key s 3 2 (live p.v) (word j) dead unset t

theorem positive [UnitEntry] (p : Pair) (key : Bool) (s : StateTb)
    (fit : p.j < Retained.limit) (pos : 0 < p.j) :
    Steps selected (columnIn (columnId key) p.k s p.v p.t p.i p.j) (p.borrowEnd key s) := by
  let pc := p.testing key s
  have test : Steps selected (columnIn (columnId key) p.k s p.v p.t p.i p.j)
      (pc 0 4 (liveUninitSlot .unit) unset (word p.j) dead dead dead) := by
    cases key <;> exact Steps.move rfl (Steps.move rfl (Steps.move rfl
      (Steps.one (assignAt rfl rfl rfl rfl rfl rfl rfl (valid fit) rfl rfl rfl rfl))))
  have switch : Steps selected (pc 0 4 (liveUninitSlot .unit) unset (word p.j) dead dead dead)
      (pc 2 0 (liveUninitSlot .unit) unset unset dead dead dead) := by
    cases key <;> exact Steps.move (assignAt rfl rfl rfl rfl rfl rfl
      (equal rfl rfl (nonzero fit pos)) rfl rfl rfl rfl rfl) (Steps.one rfl)
  refine test.thenDo (switch.thenDo ?_)
  cases key <;> exact Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.move rfl
    (Steps.move rfl (Steps.move rfl (Steps.one rfl))))))

theorem inclusive [UnitEntry] (p : Pair) (key : Bool) {s : StateTb} {j : Nat}
    (ref : Ref s accessorStruct p.v p.t) (fit : p.j < Retained.limit) (endEq : p.j = j+1) :
    ∃ u t, Steps selected (p.borrowEnd key s) (p.askEnd key u j t) ∧
      Stable s u ∧ Ref u accessorStruct p.v t := by
  have lent : ∃ u x, Steps selected (p.borrowEnd key s)
      (p.endPc key u 2 8 (live p.v) dead dead unset x) ∧ Stable s u ∧ Ref u accessorStruct p.v x := by
    cases key <;> exact borrow (src := 1) (dst := 10)
      (ts' := fun x => p.columnTags .none x .none .none) ref
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u, x, step, keep, loan⟩ := lent
  let pc := fun b i => p.endPc key u b i (live p.v)
  have prior : j < Retained.limit := Nat.lt_trans (by rw [endEq]; exact Nat.lt_succ_self _) fit
  have before : Steps selected (pc 2 8 dead dead unset x) (pc 2 11 unset (word p.j) unset x) := by
    cases key <;> exact Steps.move rfl (Steps.move rfl (Steps.one
      (assignAt rfl rfl rfl rfl rfl rfl rfl (valid fit) rfl rfl rfl rfl)))
  have take : Steps selected (pc 2 11 unset (word p.j) unset x)
      (pc 3 0 unset (word p.j) (pendingPair j) x) := by
    cases key <;> exact Steps.move (assignAt rfl rfl rfl rfl rfl rfl
      (checked (.inl rfl) rfl rfl (difference fit endEq))
      (validPair prior) rfl rfl rfl rfl) (Steps.one rfl)
  refine ⟨u, x, step.thenDo (before.thenDo (take.thenDo ?_)), keep, loan⟩
  cases key <;> exact Steps.move
    (assignAt rfl rfl rfl rfl rfl rfl rfl (valid prior) rfl rfl rfl rfl) (Steps.one rfl)

end Removals
