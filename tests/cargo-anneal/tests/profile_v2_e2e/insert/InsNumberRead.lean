-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsNumber

@[expose] public section

namespace Insert.Number

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


open Branch (pageImplTy pageRef address page_range)

abbrev numTag := TbTagVal.seq [.none,.none,.none]
abbrev loc := Place.mk 1 [.deref,.field 1 ty_6]

variable {s : StateTb} {aid pg : Nat} {off : UInt64} {tv : TbTagVal}

theorem Stored.copy (h : Stored s.mem aid off pg)
    (shared : Shared s pageImplTy (argument aid off) tv)
    (ls : List LocalSlot) (ts : List TbTagVal) :
    ∃ z, readFieldTb s aid off 2 12 ty_6 tv ls ts 32 =
      .ok (ty_6,some (value pg),numTag,ls,ts,z) ∧ Stable s z := by
  let start := startByte off 2
  let ⟨a,base,_,_,plain⟩ := h.backing
  let ⟨z,touched,allowed⟩ := (page_range shared).read
    (start := start) (width := 12) (high off)
  have prov : tbCheckMemProvOk z.mem aid start 12 ty_6 (value pg) = true := by
    unfold tbCheckMemProvOk
    rw [allowed.mem,base.find]
    exact plain
  have commit : tbCommitMemRead s s.mem ty_6 aid start (tbExtractPtrTag? tv)
      (some (value pg)) false = .ok (numTag,z) := by
    unfold tbCommitMemRead
    rw [show layoutOfTyV2 ty_6 = some ⟨12,2⟩ from rfl]
    dsimp only
    change tbAccessMem s (some aid) (tbExtractPtrTag? tv) start 12 .read = .ok z at touched
    rw [touched]
    dsimp only
    rw [prov]
    change Except.ok (numTag,{z with mem := s.mem}) = _
    rw [← allowed.mem]
  refine ⟨z,?_,allowed⟩
  unfold readFieldTb
  rw [h.read]
  dsimp only
  rw [commit]

abbrev slots (aid : Nat) (off : UInt64) (out : LocalSlot) :=
  [out,live (argument aid off)]

theorem Stored.project (h : Stored s.mem aid off pg)
    (shared : Shared s pageImplTy (argument aid off) tv) :
    ∃ z, evalRvalueTb {} (some 0) body_9.locals (slots aid off unset) [.none,tv] s ty_6
        (.use (.copy loc)) [] =
      .ok (value pg,numTag,slots aid off unset,[.none,tv],z) ∧ Stable s z := by
  let ls := slots aid off unset
  let ts := [TbTagVal.none,tv]
  let ⟨z,step,pres⟩ := h.copy shared ls ts
  refine ⟨z,?_,pres⟩
  have read : evalOperandToSlotTb body_9.locals ls ts s (.copy loc) =
      .ok (ty_6,some (value pg),numTag,ls,ts,z) := step
  dsimp only [evalRvalueTb]
  rw [read]
  rfl

end Insert.Number
