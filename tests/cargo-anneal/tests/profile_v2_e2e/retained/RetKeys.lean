-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetValues

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader
theorem getKeys [UnitEntry] {p : Pair} {s : StateTb} {n bv : Nat}
    {fmt : Layout} {raw : Bytes} {positions : Nat → Option Nat}
    (av : Nat) (contract : Column lengthKeysId fmt raw n positions)
    (page : Page s p.v fmt raw n) (shared : Shared s accessorStruct p.v p.t)
    (below : Below s.nextFrameId s.tbState.frames)
    (range : p.i < p.j) (bound : p.j ≤ n) (fit : bv < Retained.limit)
    (measure : Retained.distance raw.length positions p.i p.j = some bv) :
    ∃ z, Steps selected (p.keys s 3 av dead dead dead dead .none)
      (p.sum z 3 av bv dead dead dead) ∧ Stable s z := by
  have before : Steps selected (p.keys s 3 av dead dead dead dead .none)
      (p.keys s 5 av unset unset dead dead .none) := by
    refine Steps.move (t := p.keys s 4 av unset dead dead dead .none) rfl ?_
    exact Steps.one rfl
  have lent : ∃ u x, Steps selected (p.keys s 5 av unset unset dead dead .none)
      (p.keys u 6 av unset (live p.v) dead dead x) ∧ Stable s u ∧ Ref u accessorStruct p.v x := by
    exact borrow (src := 1) (dst := 9) (ts' := p.tags .none)
      (page.header.ref shared) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u, x, step, keep, ref⟩ := lent
  have small : p.j < Retained.limit :=
    Nat.lt_of_le_of_lt (Nat.le_trans bound page.header.fit) (by decide)
  let pc := fun i m n => p.keys u i av unset (live p.v) m n x
  let src := pc 10 (word p.i) (word p.j)
  have args : Steps selected (pc 6 dead dead) src := by
    refine Steps.move (t := pc 7 unset dead) rfl ?_
    refine Steps.move (t := pc 8 (word p.i) dead) ?_ ?_
    · exact assignAt rfl rfl rfl rfl rfl rfl rfl (valid (Nat.lt_trans range small)) rfl rfl rfl rfl
    refine Steps.move (t := pc 9 (word p.i) unset) rfl ?_
    exact Steps.one (assignAt rfl rfl rfl rfl rfl rfl rfl (valid small) rfl rfl rfl rfl)
  have view : Stable u src := overlay _ _
  let prior := keep.trans view
  let endAt := fun z i a b c => p.sum z i av bv a b c
  have ran : ∃ z, Steps selected src (endAt z 0 unset unset unset) ∧ Stable src z := by
    exact columnCall (outer := p.k) (src := 1) (ix := 10) (dst := 8) (target := 2)
      (ls := p.slots (word av) dead dead dead unset unset unset unset) (ts := lengthTags p.t)
      true contract (page.keep prior.toPreserve) (stillBelow prior below) range bound fit measure
      (ref.live.keep view.toPreserve) rfl (fun _ => rfl) rfl rfl rfl (fun _ _ => rfl)
  let ⟨z, done, last⟩ := ran
  refine ⟨z, before.thenDo (step.thenDo (args.thenDo (done.thenDo ?_))), prior.trans last⟩
  refine Steps.move (t := endAt z 1 unset unset dead) rfl ?_
  refine Steps.move (t := endAt z 2 unset dead dead) rfl ?_
  exact Steps.one rfl

end Removals
