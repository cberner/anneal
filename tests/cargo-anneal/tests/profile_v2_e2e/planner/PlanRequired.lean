-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PlanBytes

@[expose] public section

namespace Removals.Plan

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState

open Search (Grows)
open Search.U64 (Safe Progress Advance)

namespace Frame

open Search (Fits)

variable {s : StateTb} {n b p : Nat}

abbrev querySlots (f : Frame) (n b p : Nat) (size : LocalSlot)
    (args : List LocalSlot) :=
  [unset,word n,word b,live f.widthVal,live f.widthVal,word p,size] ++ args ++
    [dead,dead,dead,unset]

abbrev queryTags (f : Frame) (a c : TbTagVal) :=
  [TbTagVal.none,.none,.none,f.widthTag,f.widthTag,.none,.none,.none,.none,
    a,c,.none,.none,.none,.none]

abbrev emptyQuery (f : Frame) := f.queryTags .none .none
abbrev callQuery (f : Frame) := f.queryTags f.widthTag f.widthTag

abbrev queryEntry (f : Frame) (k : Link) (s : StateTb) (n b p : Nat) :=
  k.atPc s 8 0 0 (f.querySlots n b p dead [dead,dead,dead,dead]) f.emptyQuery

abbrev queryRequest (f : Frame) (k : Link) (s : StateTb) (n b p : Nat) :=
  k.atPc s 8 0 9
    (f.querySlots n b p unset [word n,word b,live f.widthVal,live f.widthVal]) f.callQuery

abbrev waiting (f : Frame) (n b p : Nat) (slot : LocalSlot) :=
  f.querySlots n b p slot [unset,unset,unset,unset]

abbrev queryReturn (f : Frame) (k : Link) (s : StateTb) (n b p : Nat) :=
  k.atPc s 8 1 0 (f.waiting n b p (word (f.occupancy n b))) f.emptyQuery

abbrev byteTypes := [unsigned,unsigned,widthTy,widthTy]

abbrev byteInputs (f : Frame) (n b : Nat) :=
  [(unsigned,usize n),(unsigned,usize b),(widthTy,f.widthVal),(widthTy,f.widthVal)]

theorem byteValid (f : Frame) (m : MemoryState) (hn : Fits n) (hb : Fits b) :
    Valid m (f.byteInputs n b) byteTypes (f.byteArgs n b) := by
  refine ⟨rfl,rfl,?_,?_,?_,?_⟩
  · change (checkValV2 (usize n) Search.uint &&
      (checkValV2 (usize b) Search.uint && checkArgsMatchV2 [f.widthVal,f.widthVal] [widthTy,widthTy])) = _
    rw [hn.valid,hb.valid]
    cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> rfl
  all_goals cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> rfl

theorem widthValid (f : Frame) : checkValV2 f.widthVal widthTy = true := by
  cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> rfl

theorem setup (f : Frame) (k : Link) (s : StateTb) (p : Nat) (hn : Fits n) (hb : Fits b) :
    Steps f.prog (f.queryEntry k s n b p) (f.queryRequest k s n b p) := by
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl hn.valid rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl hb.valid rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl f.widthValid rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  exact Steps.one (assignAt rfl rfl rfl rfl rfl rfl rfl f.widthValid rfl rfl rfl rfl)

abbrev waitFrame (f : Frame) (k : Link) (n b p : Nat) :=
  k.frame 8 0 9 (f.waiting n b p unset) f.emptyQuery

abbrev childLink (f : Frame) (k : Link) (s : StateTb) (n b p : Nat) :=
  nextLink s (f.waitFrame k n b p) k.rest 6 1

theorem enter_bytes (f : Frame) (k : Link) (p : Nat)
    (below : Below s.nextFrameId s.tbState.frames) (hn : Fits n) (hb : Fits b) :
    Steps f.prog (f.queryRequest k s n b p) (f.byteEntry (f.childLink k s n b p) (push s) n b) ∧
    Preserve s (push s) ∧ Top (push s) s.nextFrameId s.tbState.frames := by
  let st := f.queryRequest k s n b p
  have atCall : Stable s st := overlay _ _
  let ⟨run,pres,top⟩ := plain (s := st) (pr := f.prog) (body := body_13) (id := 13)
    (ts := f.byteTags) (caller := f.waitFrame k n b p) (rest := k.rest) (dst := 6) (target := 1)
    (f.byteValid _ hn hb) below rfl rfl rfl
    (by cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> rfl)
    (by cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> rfl)
  have same : Stable (push st) (push s) := overlay _ _
  exact ⟨run,(atCall.toPreserve.trans pres).trans same.toPreserve,same.top top⟩

end Frame
end Removals.Plan
