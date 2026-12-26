-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetFirstValue

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

theorem valueInvoke [UnitEntry] (p : ValueArgs) {s : StateTb} {n j x : Nat} {t : TbTagVal}
    {fmt : Layout} {raw : Bytes} {key : Bool} {pos : Nat → Option Nat}
    (reader : Reader key true fmt raw n pos)
    (page : Page s p.v fmt raw n) (below : Below s.nextFrameId s.tbState.frames)
    (index : j < n) (fit : raw.length < Retained.limit)
    (measured : pos (j+1) = some x) (le : x ≤ raw.length) (loan : Ref s accessorStruct p.v t) :
    ∃ z, Steps selected (p.invoke s key j t) (p.output z x) ∧ Stable s z := by
  let src := p.invoke s key j t
  have view : Stable s src := by cases key <;> exact overlay _ _
  have ran : ∃ z, Steps selected src (p.response z key x) ∧ Stable src z := by
    exact getterCall (outer := p.k) (owner := valueStartId) (tys := valueStartBody.locals)
      (src := if key then 3 else 6) (ix := 2) (dst := 0) (target := if key then 4 else 7)
      (ls := p.invokeSlots key unset unset unset) (ts := p.tags .none .none .none .none)
      true reader (page.keep view.toPreserve) (stillBelow view below) index fit measured le
      (loan.live.keep view.toPreserve) (by cases key <;> rfl) (fun _ => by cases key <;> rfl)
      (by cases key <;> rfl) (by cases key <;> rfl) rfl (fun _ _ _ => by cases key <;> rfl)
  let ⟨z, done, final⟩ := ran
  refine ⟨z, done.thenDo ?_, view.trans final⟩
  cases key <;> exact Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.one rfl)))

/-- The entry contract for value_start is derived entirely from the
key_end and value_end routines. In particular index zero uses the last
key boundary, including when keys have variable widths. -/
theorem valuePositions [UnitEntry] {fmt : Layout} {raw : Bytes} {n base : Nat}
    (small : raw.length < Retained.limit)
    (atBase : Retained.keyPositions fmt raw n n = some base)
    (keys : Reader true true fmt raw n (Retained.keyPositions fmt raw n))
    (values : Reader false true fmt raw n (Retained.valuePositions fmt raw n base)) :
    Positions false fmt raw n (Retained.valuePositions fmt raw n base) := by
  intro last
  cases last with
  | true => exact values
  | false =>
    intro s v t i x k page shared below index measure le
    let p : ValueArgs := ⟨k,v,t,i⟩
    let ref := page.header.ref shared
    have step : ∃ z, Steps selected (p.input s) (p.output z x) ∧ Stable s z := by
      change Retained.valuePositions fmt raw n base p.i = some x at measure
      change p.i < n at index
      cases h : p.i with
      | zero =>
        rw [h] at measure index
        have origin : Retained.valuePositions fmt raw n base 0 = some base := by
          unfold Retained.valuePositions Retained.boundary
          cases fmt.valueWidth <;> rfl
        rw [origin] at measure
        cases measure
        have existsLast : ∃ j, n = j + 1 := by
          cases n with
          | zero => exact False.elim (Nat.not_lt_zero _ index)
          | succ j => exact ⟨j,rfl⟩
        let ⟨j, eq⟩ := existsLast
        subst n
        let ⟨u, a, setup, ku, loan⟩ := atFirst p page.header ref below h
        let ⟨z, run, kz⟩ := valueInvoke p keys (page.keep ku.toPreserve)
          (stillBelow ku below) (Nat.lt_succ_self j) small atBase le loan
        exact ⟨z, setup.thenDo run, ku.trans kz⟩
      | succ j =>
        have fit : p.i < Retained.limit :=
          Nat.lt_trans index (Nat.lt_of_le_of_lt page.header.fit (by decide))
        let ⟨u, a, setup, ku, loan⟩ := atPrevious p ref fit h
        rw [h] at measure index
        let ⟨z, run, kz⟩ := valueInvoke p values (page.keep ku.toPreserve)
          (stillBelow ku below) (Nat.lt_trans (Nat.lt_succ_self j) index) small measure le loan
        exact ⟨z, setup.thenDo run, ku.trans kz⟩
    let ⟨z, done, keep⟩ := step
    exact ⟨z, _, _, done, keep, fun _ => rfl⟩

/-- Position-reader interfaces that remain after executing the retained
calculation and its dependent column routines. Both are end lookups. -/
structure EndReaders [UnitEntry] (fmt : Layout) (raw : Bytes) (n : Nat) : Prop where
  key : ∀ {s v}, Page s v fmt raw n → Search.EndCalls s v fmt raw n
  value : ∀ base, Retained.keyPositions fmt raw n n = some base →
    Reader false true fmt raw n (Retained.valuePositions fmt raw n base)

theorem EndReaders.readers [UnitEntry] {fmt : Layout} {raw : Bytes} {xs : List Entry}
    (ends : EndReaders fmt raw xs.length) (fit : LeafFits fmt raw xs)
    (small : raw.length < Retained.limit) : Readers fmt raw xs.length := by
  have keys : Positions true fmt raw xs.length (Retained.keyPositions fmt raw xs.length) :=
    keyPositions fit small ends.key
  exact ⟨keys, fun base h => valuePositions small h (keys true) (ends.value base h)⟩

end Removals
