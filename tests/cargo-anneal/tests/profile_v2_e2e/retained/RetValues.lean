-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetColumn

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

structure Pair where
  k : Link
  v : Val
  t : TbTagVal
  i : Nat
  j : Nat

abbrev Pair.slots (p : Pair) (a x l r b y m n : LocalSlot) :=
  [unset,live p.v,word p.i,word p.j,a,x,l,r,b,y,m,n,unset]

abbrev Pair.tags (p : Pair) (x y : TbTagVal) :=
  [TbTagVal.none,p.t,.none,.none,.none,x,.none,.none,.none,y,.none,.none,.none]

abbrev Pair.vals (p : Pair) (s : StateTb) (ix : Nat) (a x l r : LocalSlot) (t : TbTagVal) :=
  p.k.atPc s lengthPairsId 0 ix (p.slots a x l r dead dead dead dead) (p.tags t .none)

abbrev Pair.keys (p : Pair) (s : StateTb) (ix av : Nat) (b y m n : LocalSlot) (t : TbTagVal) :=
  p.k.atPc s lengthPairsId 1 ix (p.slots (word av) dead dead dead b y m n) (p.tags .none t)

abbrev Pair.sum (p : Pair) (s : StateTb) (ix av bv : Nat) (y m n : LocalSlot) :=
  p.k.atPc s lengthPairsId 2 ix (p.slots (word av) dead dead dead (word bv) y m n)
    (lengthTags p.t)

theorem getValues [UnitEntry] {p : Pair} {s : StateTb} {n av : Nat}
    {fmt : Layout} {raw : Bytes} {positions : Nat → Option Nat}
    (contract : Column lengthValuesId fmt raw n positions)
    (page : Page s p.v fmt raw n) (shared : Shared s accessorStruct p.v p.t)
    (below : Below s.nextFrameId s.tbState.frames)
    (range : p.i < p.j) (bound : p.j ≤ n) (fit : av < Retained.limit)
    (measure : Retained.distance raw.length positions p.i p.j = some av) :
    ∃ z, Steps selected (lengthIn p.k s p.v p.t p.i p.j)
      (p.keys z 3 av dead dead dead dead .none) ∧ Stable s z := by
  have before : Steps selected (lengthIn p.k s p.v p.t p.i p.j)
      (p.vals s 2 unset unset dead dead .none) := by
    refine Steps.move (t := p.vals s 1 unset dead dead dead .none) rfl ?_
    exact Steps.one rfl
  have lent : ∃ u x, Steps selected (p.vals s 2 unset unset dead dead .none)
      (p.vals u 3 unset (live p.v) dead dead x) ∧ Stable s u ∧ Ref u accessorStruct p.v x := by
    exact borrow (src := 1) (dst := 5) (ts' := fun x => p.tags x .none)
      (page.header.ref shared) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u, x, step, keep, ref⟩ := lent
  have small : p.j < Retained.limit :=
    Nat.lt_of_le_of_lt (Nat.le_trans bound page.header.fit) (by decide)
  let pc := fun i m n => p.vals u i unset (live p.v) m n x
  let src := pc 7 (word p.i) (word p.j)
  have args : Steps selected (pc 3 dead dead) src := by
    refine Steps.move (t := pc 4 unset dead) rfl ?_
    refine Steps.move (t := pc 5 (word p.i) dead) ?_ ?_
    · exact assignAt rfl rfl rfl rfl rfl rfl rfl (valid (Nat.lt_trans range small)) rfl rfl rfl rfl
    refine Steps.move (t := pc 6 (word p.i) unset) rfl ?_
    exact Steps.one (assignAt rfl rfl rfl rfl rfl rfl rfl (valid small) rfl rfl rfl rfl)
  have view : Stable u src := overlay _ _
  let prior := keep.trans view
  let endAt := fun z i a b c => p.k.atPc z lengthPairsId 1 i
    (p.slots (word av) a b c dead dead dead dead) (lengthTags p.t)
  have ran : ∃ z, Steps selected src (endAt z 0 unset unset unset) ∧ Stable src z := by
    exact columnCall (outer := p.k) (src := 0) (ix := 7) (dst := 4) (target := 1)
      (ls := p.slots unset unset unset unset dead dead dead dead) (ts := lengthTags p.t)
      false contract (page.keep prior.toPreserve) (stillBelow prior below) range bound fit measure
      (ref.live.keep view.toPreserve) rfl (fun _ => rfl) rfl rfl rfl (fun _ _ => rfl)
  let ⟨z, done, last⟩ := ran
  refine ⟨z, before.thenDo (step.thenDo (args.thenDo (done.thenDo ?_))), prior.trans last⟩
  refine Steps.move (t := endAt z 1 unset unset dead) rfl ?_
  refine Steps.move (t := endAt z 2 unset dead dead) rfl ?_
  exact Steps.one rfl

end Removals
