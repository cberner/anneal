-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetGet

@[expose] public section

namespace Removals.Large

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

/-- The receiver and its currently active shared tag. -/
structure Receiver where
  k : Link
  v : Val
  t : TbTagVal

namespace Receiver

variable {r : Receiver} {s : StateTb} {n : Nat}

abbrev slots (r : Receiver) (out value loan last count temp pair : LocalSlot) :=
  [out,live r.v,value,loan,last,count,temp,pair]

abbrev tags (r : Receiver) (value loan temp : TbTagVal) :=
  [TbTagVal.none,r.t,value,loan,.none,.none,temp,.none]

abbrev before (r : Receiver) (s : StateTb) (i : Nat) (value loan last n temp : LocalSlot)
    (x y : TbTagVal) :=
  r.k.atPc s totalLengthId 0 i (r.slots unset value loan last n temp unset) (r.tags .none x y)

abbrev initial (r : Receiver) (s : StateTb) :=
  r.before s 0 dead dead dead dead dead .none .none

abbrev ask (r : Receiver) (s : StateTb) (x y : TbTagVal) :=
  r.before s 7 unset (live r.v) unset unset (live r.v) x y

abbrev counted (r : Receiver) (s : StateTb) (x : TbTagVal) (n : Nat) :=
  r.k.atPc s totalLengthId 1 0 (r.slots unset unset (live r.v) unset (word n) unset unset)
    (r.tags .none x .none)

/-- Establish both loans before computing the last value index. The
first loan survives num_pairs' entry protector and remains usable by
the subsequent value_end call. -/
theorem count [UnitEntry] (header : Header s.mem r.v n) (below : Below s.nextFrameId s.tbState.frames)
    (ref : Ref s accessorStruct r.v r.t) :
    ∃ z x, Steps selected (r.initial s) (r.counted z x n) ∧ Stable s z ∧ Ref z accessorStruct r.v x := by
  have first : Steps selected (r.initial s)
      (r.before s 2 unset unset dead dead dead .none .none) :=
    Steps.move rfl (Steps.one rfl)
  have lent : ∃ u x, Steps selected (r.before s 2 unset unset dead dead dead .none .none)
      (r.before u 3 unset (live r.v) dead dead dead x .none) ∧ Stable s u ∧ Ref u accessorStruct r.v x := by
    exact borrow (src := 1) (dst := 3) (ts' := fun x => r.tags .none x .none)
      ref rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u,x,step,keep,loan⟩ := lent
  have temp : Steps selected (r.before u 3 unset (live r.v) dead dead dead x .none)
      (r.before u 6 unset (live r.v) unset unset unset x .none) :=
    Steps.move rfl (Steps.move rfl (Steps.one rfl))
  have again : ∃ v y, Steps selected (r.before u 6 unset (live r.v) unset unset unset x .none)
      (r.ask v x y) ∧ Stable u v ∧ Ref v accessorStruct r.v y := by
    exact borrow (src := 1) (dst := 6) (ts' := r.tags .none x)
      (ref.keep keep.toPreserve) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨v,y,next,same,second⟩ := again
  let q := r.ask v x y
  have view : Stable v q := overlay _ _
  let prior := keep.trans (same.trans view)
  have priorBelow : Below q.nextFrameId q.tbState.frames := by
    rw [prior.frames]
    exact fun _ h => Nat.lt_of_lt_of_le (below _ h) prior.next
  have seen : ∃ z, Steps selected q (r.counted z x n) ∧ Stable q z := by
    exact getCount (outer := r.k) (owner := totalLengthId) (tys := totalLengthBody.locals)
      (src := 0) (i := 7) (dst := 5) (target := 1)
      (ls := r.slots unset unset (live r.v) unset unset unset unset) (ts := r.tags .none x .none)
      (header.keep prior.toPreserve) priorBelow (second.live.keep view.toPreserve)
      rfl (fun _ => rfl) rfl rfl rfl (fun _ _ => rfl)
  let ⟨z,done,final⟩ := seen
  exact ⟨z,x,first.thenDo (step.thenDo (temp.thenDo (next.thenDo done))),prior.trans final,
    loan.keep ((same.trans view).trans final).toPreserve⟩

end Receiver

end Removals.Large
