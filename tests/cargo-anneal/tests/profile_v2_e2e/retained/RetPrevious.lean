-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetKeyBridge

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

/-- The index passed to value_start is zero at the beginning of the
value section. Its predecessor otherwise indexes the same value column. -/
structure ValueArgs where
  k : Link
  v : Val
  t : TbTagVal
  i : Nat

abbrev ValueArgs.slots (p : ValueArgs) (out test x a j n b pair c l m pred : LocalSlot) :=
  [out,live p.v,word p.i,test,x,a,j,n,b,pair,c,l,m,pred]

abbrev ValueArgs.tags (p : ValueArgs) (out a b c : TbTagVal) :=
  [out, p.t, .none, .none, .none, a, .none,
   .none, b, .none, c, .none, .none, .none]

noncomputable abbrev ValueArgs.input (p : ValueArgs) (s : StateTb) :=
  getterIn false false p.k s p.v p.t p.i

abbrev ValueArgs.first (p : ValueArgs) (s : StateTb) (bb atIx : Nat)
    (a j n b pair : LocalSlot) (atv btv : TbTagVal) :=
  p.k.atPc s valueStartId bb atIx
    (p.slots unset unset dead a j n b pair dead dead dead unset)
    (p.tags .none atv btv .none)

abbrev ValueArgs.previous (p : ValueArgs) (s : StateTb) (bb atIx : Nat)
    (c l m pred : LocalSlot) (ctv : TbTagVal) :=
  p.k.atPc s valueStartId bb atIx
    (p.slots unset unset dead dead dead dead dead unset c l m pred)
    (p.tags .none .none .none ctv)

abbrev ValueArgs.invokeSlots (p : ValueArgs) (key : Bool) (out a b : LocalSlot) :=
  if key then p.slots out unset dead a b dead dead unset dead dead dead unset
  else p.slots out unset dead dead dead dead dead unset a b dead unset

abbrev ValueArgs.invoke (p : ValueArgs) (s : StateTb) (key : Bool) (idx : Nat) (tv : TbTagVal) :=
  if key then p.first s 3 2 (live p.v) (word idx) dead dead unset tv .none
  else p.previous s 6 2 (live p.v) (word idx) dead unset tv

abbrev ValueArgs.response (p : ValueArgs) (s : StateTb) (key : Bool) (x : Nat) :=
  p.k.atPc s valueStartId (if key then 4 else 7) 0
    (p.invokeSlots key (live (optionWord x)) unset unset) (p.tags someTag .none .none .none)

abbrev ValueArgs.output (p : ValueArgs) (s : StateTb) (x : Nat) :=
  getterOut false false p.k s x
    [live p.v,word p.i,dead,dead,dead,dead,dead,dead,unset,dead,dead,dead,unset]
    [p.t,.none,.none,.none,.none,.none,.none,.none,.none,.none,.none,.none,.none]

theorem atPrevious [UnitEntry] (p : ValueArgs) {s : StateTb} {j : Nat}
    (ref : Ref s accessorStruct p.v p.t) (fit : p.i < Retained.limit) (previous : p.i = j+1) :
    ∃ u t, Steps selected (p.input s) (p.invoke u false j t) ∧
      Stable s u ∧ Ref u accessorStruct p.v t := by
  have pos : 0 < p.i := by rw [previous]; exact Nat.zero_lt_succ _
  have before : Steps selected (p.input s) (p.previous s 5 2 unset dead dead unset .none) := by
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl (valid fit) rfl rfl rfl rfl) ?_
    refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl (equal rfl rfl (nonzero fit pos))
      rfl rfl rfl rfl rfl) ?_
    exact Steps.move rfl (Steps.move rfl (Steps.one rfl))
  let pc := fun u => p.previous u 5
  have lent : ∃ u x, Steps selected (pc s 2 unset dead dead unset .none)
      (pc u 3 (live p.v) dead dead unset x) ∧ Stable s u ∧ Ref u accessorStruct p.v x := by
    exact borrow (src := 1) (dst := 10) (ts' := p.tags .none .none .none)
      ref rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u, x, step, keep, loan⟩ := lent
  have small : j < Retained.limit := Nat.lt_trans (by rw [previous]; exact Nat.lt_succ_self _) fit
  refine ⟨u, x, before.thenDo (step.thenDo ?_), keep, loan⟩
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl (valid fit) rfl rfl rfl rfl) ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (checked (.inl rfl) rfl rfl (difference fit previous)) (validPair small) rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl (valid small) rfl rfl rfl rfl) ?_
  exact Steps.one rfl

end Removals
