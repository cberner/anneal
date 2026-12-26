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
public import RetEdgeMath

@[expose] public section

namespace Removals.Large

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

namespace Receiver

abbrev invoke (r : Receiver) (s : StateTb) (t : TbTagVal) (j : Nat) :=
  r.k.atPc s totalLengthId 2 2
    (r.slots unset unset (live r.v) (word j) dead dead unset) (r.tags .none t .none)

abbrev response (r : Receiver) (s : StateTb) (i x : Nat) (loan index : LocalSlot) :=
  r.k.atPc s totalLengthId 3 i
    (r.slots unset (live (optionWord x)) loan index dead dead unset) (r.tags someTag .none .none)

abbrev finalSlots (r : Receiver) (x : Nat) :=
  r.slots (word x) dead dead dead dead dead unset

abbrev finished (r : Receiver) (s : StateTb) (x : Nat) :=
  r.k.atPc s totalLengthId 4 1 (r.finalSlots x) (r.tags .none .none .none)

theorem last [UnitEntry] (r : Receiver) (s : StateTb) (t : TbTagVal) {j : Nat}
    (fit : j+1 < Retained.limit) :
    Steps selected (r.counted s t (j+1)) (r.invoke s t j) := by
  have small := Nat.lt_trans (Nat.lt_succ_self j) fit
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (checked (.inl rfl) rfl rfl (difference fit rfl)) (validPair small) rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl (valid small) rfl rfl rfl rfl) ?_
  exact Steps.one rfl

theorem read [UnitEntry] {r : Receiver} {s : StateTb} {n j x : Nat} {t : TbTagVal}
    {fmt : Layout} {raw : Bytes} {pos : Nat → Option Nat}
    (contract : Reader false true fmt raw n pos)
    (page : Page s r.v fmt raw n) (below : Below s.nextFrameId s.tbState.frames)
    (index : j < n) (fit : raw.length < Retained.limit)
    (measure : pos (j+1) = some x) (le : x ≤ raw.length)
    (loan : Ref s accessorStruct r.v t) :
    ∃ z, Steps selected (r.invoke s t j) (r.finished z x) ∧ Stable s z := by
  let src := r.invoke s t j
  have view : Stable s src := overlay _ _
  have ran : ∃ z, Steps selected src (r.response z 0 x unset unset) ∧ Stable src z := by
    exact getterCall (outer := r.k) (owner := totalLengthId) (tys := totalLengthBody.locals)
      (src := 2) (ix := 2) (dst := 2) (target := 3)
      (ls := r.slots unset unset unset unset dead dead unset) (ts := r.tags .none .none .none)
      true contract (page.keep view.toPreserve) below index fit measure le
      (loan.live.keep view.toPreserve) rfl (fun _ => rfl)
      rfl rfl rfl (fun _ _ _ => rfl)
  let ⟨z,done,final⟩ := ran
  let st := r.response z 2 x dead dead
  have retire : Steps selected (r.response z 0 x unset unset) st := Steps.move rfl (Steps.one rfl)
  have small := Nat.lt_of_le_of_lt le fit
  have take : Steps selected st (r.finished st x) := by
    exact Steps.move (eval_core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (unwrap _ _ small) (write_at (valid small) rfl rfl rfl rfl)) (Steps.one rfl)
  exact ⟨z,done.thenDo (retire.thenDo take),view.trans final⟩

/-- Execute total_length through its final instruction. The inclusive
index passed to value_end is formed by checked subtraction. -/
theorem total [UnitEntry] {r : Receiver} {s : StateTb} {n x : Nat}
    {fmt : Layout} {raw : Bytes} {pos : Nat → Option Nat}
    (contract : Reader false true fmt raw n pos)
    (page : Page s r.v fmt raw n) (below : Below s.nextFrameId s.tbState.frames)
    (ref : Ref s accessorStruct r.v r.t) (positive : 0 < n)
    (fit : raw.length < Retained.limit) (measure : pos n = some x) (le : x ≤ raw.length) :
    ∃ z, Steps selected (r.initial s) (r.finished z x) ∧ Stable s z := by
  cases n with
  | zero => cases positive
  | succ j =>
    let ⟨u,t,first,prior,loan⟩ := count page.header below ref
    have hi : j+1 < Retained.limit := Nat.lt_of_le_of_lt page.header.fit (by decide)
    let ⟨z,body,keep⟩ := read (r := r) contract (page.keep prior.toPreserve)
      (stillBelow prior below) (Nat.lt_succ_self j) fit measure le loan
    exact ⟨z,first.thenDo ((last r u t hi).thenDo body),prior.trans keep⟩

end Receiver
end Removals.Large
