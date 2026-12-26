-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetCallCount

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

theorem atFirst [UnitEntry] (p : ValueArgs) {s : StateTb} {last : Nat}
    (header : Header s.mem p.v (last + 1)) (ref : Ref s accessorStruct p.v p.t)
    (below : Below s.nextFrameId s.tbState.frames) (first : p.i = 0) :
    ∃ z t, Steps selected (p.input s) (p.invoke z true last t) ∧
      Stable s z ∧ Ref z accessorStruct p.v t := by
  let before := fun u => p.first u 1
  have enter : Steps selected (p.input s)
      (before s 2 unset dead dead dead unset .none .none) := by
    unfold before ValueArgs.input ValueArgs.first ValueArgs.slots
    rw [first]
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    exact Steps.move rfl (Steps.one rfl)
  have lent : ∃ u x, Steps selected (before s 2 unset dead dead dead unset .none .none)
      (before u 3 (live p.v) dead dead dead unset x .none) ∧ Stable s u ∧ Ref u accessorStruct p.v x := by
    exact borrow (src := 1) (dst := 5) (ts' := fun x => p.tags .none x .none .none)
      ref rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u, x, step, keep, loan⟩ := lent
  have temp : Steps selected (before u 3 (live p.v) dead dead dead unset x .none)
      (before u 6 (live p.v) unset unset unset unset x .none) :=
    Steps.move rfl (Steps.move rfl (Steps.one rfl))
  have again : ∃ v y, Steps selected (before u 6 (live p.v) unset unset unset unset x .none)
      (p.query v x y) ∧ Stable u v ∧ Ref v accessorStruct p.v y := by
    exact borrow (src := 1) (dst := 8) (ts' := fun y => p.tags .none x y .none)
      (ref.keep keep.toPreserve) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨v, y, next, same, second⟩ := again
  let prior := keep.trans same
  let ⟨z, measured, final⟩ := callCount (p := p) (x := x) (header.keep prior.toPreserve)
    (stillBelow prior below) second
  have small : last + 1 < Retained.limit := Nat.lt_of_le_of_lt header.fit (by decide)
  have fit := Nat.lt_trans (Nat.lt_succ_self last) small
  have tail : Steps selected (p.counted z (last+1) x) (p.invoke z true last x) := by
    refine Steps.move rfl ?_
    refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
      (checked (.inl rfl) rfl rfl (difference small rfl)) (validPair fit) rfl rfl rfl rfl) ?_
    refine Steps.move rfl ?_
    refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl (valid fit) rfl rfl rfl rfl) ?_
    exact Steps.one rfl
  exact ⟨z, x, enter.thenDo (step.thenDo (temp.thenDo (next.thenDo (measured.thenDo tail)))),
    prior.trans final, loan.keep (same.trans final).toPreserve⟩

end Removals
