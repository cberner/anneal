-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PlanFinish
public import PlanLoans
public import RetNested

@[expose] public section

namespace Removals.Plan

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState

open Search.U64 (Safe Progress)

namespace Frame

abbrev pairSite (f : Frame) : ReturnSite :=
  ⟨f.k,f.id,0,5,6,1,f.method.locals,
    f.fromPair dead dead unset unset unset,f.noTags⟩

variable {s : StateTb} {fmt : Layout} {raw : Bytes} {xs : List Entry} {ids : List Nat}

private theorem measure (f : Frame)
    (safe : Safe s) (below : Below s.nextFrameId s.tbState.frames)
    (leaf : Ref s accessorStruct f.leaf f.leafTag)
    (slice : Ref s indicesTy f.indices f.indicesTag)
    (src : Source s f.leaf fmt raw xs.length)
    (decoded : decodePage fmt raw = some (.leaf xs)) (fits : LeafFits fmt raw xs)
    (small : raw.length < Retained.limit)
    (buffer : Buffer s.mem f.q 0 ids) (size : ids.length = f.len.toNat)
    (ordered : Retained.ValidIndices xs.length 0 ids) :
    ∃ kept cut z, Retained.Erases 0 xs ids kept cut ∧ Progress s z ∧ MapperSlot s.mem z.mem ∧
      Steps f.prog (f.initial s) (f.returned z kept.length (payloadBytes kept)) := by
  letI : UnitEntry := ⟨f.id⟩
  let ⟨u,x,y,loans,first,left,right⟩ := f.loans leaf slice
  let st := f.ask u x y
  have atCall : Stable u st := overlay _ _
  have prior := Progress.stable (first.trans atCall)
  have call : evalStepTbWith selected {} 0 st = continuing
      (enterCalleeTb {} selected f.pairSite.suspended f.k.rest st retainId retainBody
        [(Anneal.Redb.LeafField.accessor,f.leaf),(Retained.indexSlice,f.indices)] [x,y]
        (localPlace 6) (some 1)) := by
    cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> rfl
  have back : f.pairSite.ReturnsTo st f.p f.q f.len := by
    intro v a b rows
    cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> rfl
  have dst : ∀ v, resolvePlaceDestTb f.method.locals f.pairSite.ls f.pairSite.ts v
      (localPlace 6) retTy = .ok (imm 6,v) := by
    intro v
    cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> rfl
  let ⟨kept,cut,z,edit,run,after,slot⟩ := f.pairSite.invoke (s := st) (old := none)
    (ls' := fun v => f.fromPair dead dead (live v) unset unset) (ts' := f.withPair)
    (prior.safe safe) (prior.below below) (left.keep atCall.toPreserve)
    (right.keep atCall.toPreserve) (src.grow prior.grow) decoded fits small
    (buffer.grow prior.grow) size ordered call back dst rfl (fun _ => rfl) rfl
  refine ⟨kept,cut,z,edit,prior.trans after,?_,loans.thenDo run⟩
  rw [← (first.trans atCall).mem]
  exact slot

/-- The exact captured planner up to the service query. Erasing every
row returns Delete directly, with no dependence on the page allocator.
On nonempty survivors, the page-size query is the next operation. -/
theorem «prefix» (f : Frame)
    (safe : Safe s) (below : Below s.nextFrameId s.tbState.frames)
    (leaf : Ref s accessorStruct f.leaf f.leafTag)
    (slice : Ref s indicesTy f.indices f.indicesTag)
    (src : Source s f.leaf fmt raw xs.length)
    (decoded : decodePage fmt raw = some (.leaf xs)) (fits : LeafFits fmt raw xs)
    (small : raw.length < Retained.limit)
    (buffer : Buffer s.mem f.q 0 ids) (size : ids.length = f.len.toNat)
    (ordered : Retained.ValidIndices xs.length 0 ids) :
    ∃ kept cut z, Retained.Erases 0 xs ids kept cut ∧ Progress s z ∧ MapperSlot s.mem z.mem ∧
      (if kept.length = 0 then
        Steps f.prog (f.initial s) (f.finished z 0 0 unset .none)
       else
        Steps f.prog (f.initial s) (f.atService z kept.length (payloadBytes kept))) := by
  let ⟨kept,cut,u,edit,pres,slot,run⟩ :=
    f.measure safe below leaf slice src decoded fits small buffer size ordered
  have count : kept.length ≤ xs.length := by rw [edit.count]; exact Nat.le_add_right _ _
  have n : kept.length < Retained.limit :=
    Nat.lt_of_le_of_lt (Nat.le_trans count fits.2.1) (by decide)
  have b : payloadBytes kept < Retained.limit :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) (edit.fits fits)) small
  have start := run.thenDo (f.classify u n b)
  cases Decidable.em (kept.length = 0) with
  | inl empty =>
    refine ⟨kept,cut,u,edit,pres,slot,?_⟩
    rw [ite_eq_left empty]
    rw [ite_eq_left empty,empty] at start
    exact start.thenDo (f.empty u (payloadBytes kept))
  | inr nonempty =>
    rw [ite_eq_right nonempty] at start
    let ⟨z,widths,after⟩ := f.widths (pres.below below) n b
    refine ⟨kept,cut,z,edit,pres.trans (.stable after),?_,?_⟩
    · rw [after.mem]
      exact slot
    · rw [ite_eq_right nonempty]
      exact start.thenDo widths

end Frame
end Removals.Plan
