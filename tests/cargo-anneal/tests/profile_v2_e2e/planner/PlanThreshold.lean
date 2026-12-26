-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PlanCallBytes
public import PlanCompare
public import PlanFinish

@[expose] public section

namespace Removals.Plan

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState


open Search (Grows)
open Search.U64 (Safe Progress Advance)

namespace Frame

open Search (Fits)

variable {s u : StateTb} {n b p : Nat}

abbrev enterQuery (f : Frame) (s : StateTb) (n b : Nat)
    (ptr : PtrVal) (tag : TbTagVal) (pageSize : Nat) :=
  f.k.atPc s f.id 6 1 (f.serviceSlots n b (word pageSize) dead (live (.ptr ptr)))
    (f.serviceTags .none tag)

abbrev pending (f : Frame) (n b : Nat) (ptr : PtrVal) (merge : LocalSlot) :=
  f.slots unset (word n) (word b) dead dead dead unset unset dead merge unset
    unset unset unset unset dead dead dead (live (.ptr ptr))

abbrev suspended (f : Frame) (n b : Nat) (ptr : PtrVal) (tag : TbTagVal) :=
  f.k.frame f.id 6 1 (f.pending n b ptr unset) (f.endTags tag)

abbrev continuation (f : Frame) (s : StateTb) (n b : Nat) (ptr : PtrVal) (tag : TbTagVal) :=
  nextLink s (f.suspended n b ptr tag) f.k.rest 12 7

abbrev choose (f : Frame) (s : StateTb) (n b : Nat) (ptr : PtrVal) (tag : TbTagVal)
    (merge : Bool) :=
  f.k.atPc s f.id 7 0 (f.pending n b ptr (flag merge)) (f.endTags tag)

abbrev queryTypes := byteTypes ++ [unsigned]
abbrev queryArgs (f : Frame) (n b p : Nat) := f.byteArgs n b ++ [usize p]
abbrev queryInputs (f : Frame) (n b p : Nat) := f.byteInputs n b ++ [(unsigned,usize p)]
abbrev paramTags (f : Frame) := f.byteTags ++ [.none]

theorem queryValid (f : Frame) (m : MemoryState) (hn : Fits n) (hb : Fits b) (hp : Fits p) :
    Valid m (f.queryInputs n b p) queryTypes (f.queryArgs n b p) := by
  refine ⟨rfl,rfl,?_,?_,?_,?_⟩
  · change (checkValV2 (usize n) Search.uint && (checkValV2 (usize b) Search.uint &&
      (checkValV2 f.widthVal widthTy && (checkValV2 f.widthVal widthTy &&
        (checkValV2 (usize p) Search.uint && true))))) = _
    rw [hn.valid,hb.valid,f.widthValid,hp.valid]
    rfl
  all_goals cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> rfl

theorem enter_threshold (f : Frame) (ptr : PtrVal) (tag : TbTagVal)
    (below : Below s.nextFrameId s.tbState.frames) (hn : Fits n) (hb : Fits b) (hp : Fits p) :
    Steps f.prog (f.afterService s n b ptr tag p)
      (f.queryEntry (f.continuation s n b ptr tag) (push s) n b p) ∧
    Preserve s (push s) ∧ Top (push s) s.nextFrameId s.tbState.frames := by
  let st := f.enterQuery s n b ptr tag p
  have prior : Steps f.prog (f.afterService s n b ptr tag p) st := by
    cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> exact .one rfl
  have atCall : Stable s st := overlay _ _
  let ⟨run,pres,top⟩ := plain (s := st) (pr := f.prog) (body := body_8) (id := 8)
    (ts := f.paramTags) (caller := f.suspended n b ptr tag) (rest := f.k.rest)
    (dst := 12) (target := 7)
    (f.queryValid _ hn hb hp) below rfl rfl rfl
    (by cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> rfl)
    (by cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> rfl)
  have same : Stable (push st) (push s) := overlay _ _
  exact ⟨prior.thenDo run,(atCall.toPreserve.trans pres).trans same.toPreserve,same.top top⟩

theorem exit_threshold (f : Frame) (n b p : Nat) (ptr : PtrVal) (tag : TbTagVal) (merge : Bool)
    (progress : Progress (push s) u)
    (base : Preserve s (push s)) (top : Top (push s) s.nextFrameId s.tbState.frames) :
    ∃ v, Steps f.prog (f.queryExit (f.continuation s n b ptr tag) u n b p merge)
      (f.choose v n b ptr tag merge) ∧ Progress s v := by
  let st := f.queryExit (f.continuation s n b ptr tag) u n b p merge
  have here : Stable u st := overlay _ _
  have advanced := (Advance.preserve base).trans (progress.toAdvance.trans
    (Advance.preserve here.toPreserve))
  have ret : evalStepTbWithState f.prog {} 0 st =
      retDirect st s.nextFrameId (f.returnedSlots n b p merge) f.k f.id 7 12 f.method.locals
        (f.pending n b ptr unset) (f.endTags tag) .bool (.bool merge) .none := by
    cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> rfl
  exact Search.U64.pop advanced (here.top (progress.top top))
    (slots := f.returnedSlots n b p merge) (ty := .bool) (x := .bool merge)
    (tys := f.method.locals) (ls := f.pending n b ptr unset)
    (ts := f.endTags tag) (dst := 12) (old := none)
    (fun _ => rfl) rfl
    (fun _ => by cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> rfl)
    rfl rfl rfl ret

end Frame
end Removals.Plan
