-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RangeFrame

@[expose] public section

namespace Removals.ValueRange
open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold
open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader
open Search (Fits)
open Removals.ValueEnd (flow flowTy flowValid tryWord)

variable [UnitEntry]

theorem share (p : ValueArgs) {s : StateTb} (last : Bool) (x : Nat)
    (ref : Ref s accessorStruct p.v p.t) (index : Fits p.i) :
    ∃ u t, Steps selected (lending p s last x) (invoke p u last x t) ∧ Stable s u ∧
      Ref u accessorStruct p.v t := by
  have loan : ∃ u t, Steps selected (lending p s last x) (borrowed p u last x t) ∧
      Stable s u ∧ Ref u accessorStruct p.v t := by
    cases last with
    | false =>
      exact borrow (src := 1) (dst := 7) (ts' := fun t => flags p false .none t)
        ref rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
    | true =>
      exact borrow (src := 1) (dst := 17) (ts' := fun t => flags p true .none t)
        ref rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u,t,steps,keep,live⟩ := loan
  refine ⟨u,t,steps.thenDo ?_,keep,live⟩
  cases last <;> exact Steps.move rfl (Steps.one
    (assignAt rfl rfl rfl rfl rfl rfl rfl index.valid rfl rfl rfl rfl))

theorem invoke_reader (p : ValueArgs) {s : StateTb} {fmt : Layout} {raw : Bytes}
    {n x y : Nat} {t : TbTagVal} {pos : Nat → Option Nat} {last : Bool}
    (reader : Reader false last fmt raw n pos) (page : Page s p.v fmt raw n)
    (below : Below s.nextFrameId s.tbState.frames) (bound : p.i < n)
    (measured : pos (if last then p.i+1 else p.i) = some y) (le : y ≤ raw.length)
    (loan : Ref s accessorStruct p.v t) :
    ∃ u, Steps selected (invoke p s last x t) (response p u last x y) ∧ Stable s u := by
  let st := invoke p s last x t
  have view : Stable s st := overlay _ _
  have step : ∃ z, Steps selected st (response p z last x y) ∧ Stable st z := by
    exact getterCall (outer := p.k) (owner := rangeId) (tys := body_17.locals)
      (src := src last) (ix := start last+3) (dst := dst last) (target := target last)
      (ls := slots p last x (row unset unset unset unset unset dead)) (ts := flags p last)
      last reader (page.keep view.toPreserve) (stillBelow view below) bound page.table.size
      measured le (loan.live.keep view.toPreserve)
      (by cases last <;> rfl) (fun _ => by cases last <;> rfl)
      (by cases last <;> rfl) (by cases last <;> rfl) (by cases last <;> rfl)
      (fun _ _ _ => by cases last <;> rfl)
  let ⟨z,done,keep⟩ := step
  exact ⟨z,done,view.trans keep⟩

end Removals.ValueRange
