-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetLargeCount
public import RetRange

@[expose] public section

namespace Removals.Large

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

/-- Outer guard. The second argument is the threshold in bytes. -/
structure Guard extends Receiver where
  sz : Nat

namespace Guard

variable {g : Guard} {s : StateTb} {n : Nat}

abbrev slots (g : Guard) (out branch count temp size loan threshold : LocalSlot) :=
  [out,live g.v,word g.sz,branch,count,temp,size,loan,threshold]

abbrev tags (g : Guard) (temp loan : TbTagVal) :=
  [TbTagVal.none,g.t,.none,.none,.none,temp,.none,loan,.none]

abbrev before (g : Guard) (s : StateTb) (i : Nat) (branch count temp : LocalSlot)
    (x : TbTagVal) :=
  g.k.atPc s singleLargeId 0 i (g.slots unset branch count temp dead dead dead) (g.tags x .none)

abbrev initial (g : Guard) (s : StateTb) := g.before s 0 dead dead dead .none

abbrev counted (g : Guard) (s : StateTb) (n : Nat) :=
  g.k.atPc s singleLargeId 1 0 (g.slots unset unset (word n) unset dead dead dead)
    (g.tags .none .none)

theorem count [UnitEntry] (header : Header s.mem g.v n) (below : Below s.nextFrameId s.tbState.frames)
    (ref : Ref s accessorStruct g.v g.t) :
    ∃ z, Steps selected (g.initial s) (g.counted z n) ∧ Stable s z := by
  have first : Steps selected (g.initial s) (g.before s 3 unset unset unset .none) :=
    Steps.move rfl (Steps.move rfl (Steps.one rfl))
  have lent : ∃ u x, Steps selected (g.before s 3 unset unset unset .none)
      (g.before u 4 unset unset (live g.v) x) ∧ Stable s u ∧ Ref u accessorStruct g.v x := by
    exact borrow (src := 1) (dst := 5) (ts' := fun x => g.tags x .none)
      ref rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u,x,step,keep,loan⟩ := lent
  let q := g.before u 4 unset unset (live g.v) x
  have view : Stable u q := overlay _ _
  let prior := keep.trans view
  have priorBelow : Below q.nextFrameId q.tbState.frames := by
    rw [prior.frames]
    exact fun _ h => Nat.lt_of_lt_of_le (below _ h) prior.next
  have seen : ∃ z, Steps selected q (g.counted z n) ∧ Stable q z := by
    exact getCount (outer := g.k) (owner := singleLargeId) (tys := singleLargeBody.locals)
      (src := 0) (i := 4) (dst := 4) (target := 1)
      (ls := g.slots unset unset unset unset dead dead dead) (ts := g.tags .none .none)
      (header.keep prior.toPreserve) priorBelow (loan.live.keep view.toPreserve)
      rfl (fun _ => rfl) rfl rfl rfl (fun _ _ => rfl)
  let ⟨z,done,final⟩ := seen
  exact ⟨z,first.thenDo (step.thenDo done),prior.trans final⟩

end Guard
end Removals.Large
