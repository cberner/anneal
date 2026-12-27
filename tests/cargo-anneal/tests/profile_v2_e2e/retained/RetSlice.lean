-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetPayload
public import Anneal.MirWp.TbCalls
public import Anneal.MirWp.TbTransient

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState

abbrev indicesTy := MirTy.slice unsigned

structure Ready (a : Arguments) (s : StateTb) : Prop where
  leaf : Ref s accessorStruct a.handle a.accessor
  ids : Ref s indicesTy a.slice a.indices
  below : Below s.nextFrameId s.tbState.frames

variable {a : Arguments} {s u : StateTb} {tag : TbTagVal}

theorem Ready.keep (h : Ready a s) (pres : Stable s u) : Ready a u := by
  refine ⟨h.leaf.keep pres.toPreserve, h.ids.keep pres.toPreserve, ?_⟩
  rw [pres.frames]
  exact fun _ mem => Nat.lt_of_lt_of_le (h.below _ mem) pres.next

theorem lenCall (a : Arguments) (ref : Ref s indicesTy a.slice tag)
    (below : Below s.nextFrameId s.tbState.frames) :
    ∃ z : StateTb,
      execCoreCallTb {} 12 {} s .sliceLen [(Retained.indexSlice, a.slice)] [tag] unsigned [] =
        (.ok (usizeScalarVal a.n.toNat) z.mem, .none, z) ∧ Stable s z := by
  let ⟨mid, child, enter, keep, top, _⟩ := transient ref.live below
  let ⟨z, close, stable, _⟩ := endTransient keep top (usizeScalarVal a.n.toNat) .none
  have ok : refValidInMem mid.mem .shared indicesTy a.slice = .ok () := (ref.keep keep).valid
  refine ⟨z, ?_, stable⟩
  change (match tbBeginTransientSliceCall {} {} s Retained.indexSlice a.slice tag with
    | .error k => (CoreCallOutcome.fault k, TbTagVal.none, s)
    | .ok (fid, st, _) => tbEndTransientSliceCall fid
      (match (match refValidInMem st.mem .shared indicesTy a.slice with
        | .error k => Except.error k
        | .ok () => .ok (usizeScalarVal a.n.toNat)) with
       | .error k => (.fault k, .none, st)
       | .ok v => (.ok v st.mem, .none, st))) = _
  rw [enter]
  dsimp only
  rw [ok]
  exact close

theorem cursorValid (a : Arguments) (ref : Ref s indicesTy a.slice tag) :
    checkValV2 (.tuple [a.slice]) iterTy = true := by
  change (checkValV2 a.slice Retained.indexSlice && true) = true
  rw [ref.check]
  rfl

private theorem canIter (a : Arguments) (ref : Ref s indicesTy a.slice tag) :
    tryPayloadValidV2 s.mem iterTy (.tuple [a.slice]) = true := by
  have ok : refValidInMem s.mem .shared indicesTy a.slice = .ok () := ref.valid
  have refs : refsValidInMem s.mem iterTy (.tuple [a.slice]) = true := by
    change (((match refValidInMem s.mem .shared indicesTy a.slice with
      | .ok () => true | .error _ => false) && true) = true)
    rw [ok]
    rfl
  unfold tryPayloadValidV2
  rw [refs]
  cases a with
  | mk _ _ q n _ _ =>
    cases q with
    | mk aid off width => cases aid <;> rfl

theorem iterCall (a : Arguments) (ref : Ref s indicesTy a.slice tag)
    (below : Below s.nextFrameId s.tbState.frames) :
    ∃ z : StateTb, ∃ child : TbTagVal,
      execCoreCallTb {} 5 {} s .sliceIter [(Retained.indexSlice, a.slice)] [tag] iterTy [] =
        (.ok (.tuple [a.slice]) z.mem, .seq [child], z) ∧ Stable s z ∧
        Ref z indicesTy a.slice child := by
  let ⟨mid, child, enter, keep, top, shared⟩ := transient ref.live below
  let ⟨z, close, stable, pres⟩ := endTransient keep top (.tuple [a.slice]) (.seq [child])
  have ok : execSliceIterator mid.mem .sliceIter [(Retained.indexSlice, a.slice)] iterTy =
      .ok (.tuple [a.slice]) mid.mem := by
    have pass : (!(isSliceIteratorState iterTy || isBufferCursorV2 iterTy ||
        isSharedRecordCursor iterTy) || !MirTy.beq iterTy iterTy) = false := by
      decide +kernel
    have payload : (!checkValV2 (.tuple [a.slice]) iterTy ||
        !tryPayloadValidV2 mid.mem iterTy (.tuple [a.slice])) = false := by
      rw [cursorValid a ref, canIter a (ref.keep keep)]
      rfl
    change makeSliceIterator mid.mem iterTy [Retained.indexSlice] [a.slice] = _
    dsimp only [makeSliceIterator, iterTy]
    rw [pass, payload]
    rfl
  refine ⟨z, child, ?_, stable, shared.keep pres,
    (ref.keep stable.toPreserve).valid, ref.check⟩
  change (match tbBeginTransientSliceCall {} {} s Retained.indexSlice a.slice tag with
    | .error k => (CoreCallOutcome.fault k, TbTagVal.none, s)
    | .ok (fid, st, ct) => tbEndTransientSliceCall fid
      (execSliceIterator st.mem .sliceIter [(Retained.indexSlice, a.slice)] iterTy, .seq [ct], st)) = _
  rw [enter]
  dsimp only
  rw [ok]
  exact close

end Removals
