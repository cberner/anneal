-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import ReadStart
public import InsNew
public import LeafEntry

@[expose] public section

namespace Search.MakeEntry
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured
open Anneal.Redb.LeafField (leaf)
open Insert (Make WidthsOk)

abbrev types := [slice,widthTy,widthTy]
abbrev args (p : PtrVal) (len : UInt64) (fmt : Layout) :=
  [Val.slicePtr p len,optWidth fmt.keyWidth,optWidth fmt.valueWidth]
abbrev stamp (w : Option Nat) := if w.isSome then TbTagVal.some .none else .none
abbrev source (p : PtrVal) (len : UInt64) (fmt : Layout) (t : TbTagVal) : Make :=
  ⟨Caller.root,p,len,fmt,t,stamp fmt.keyWidth,stamp fmt.valueWidth⟩
noncomputable abbrev seeds (cm : CallerMemory) (p : PtrVal) (len : UInt64) (fmt : Layout) :=
  tbSeedEntryMemTags (SharedBorrow.rooted cm).allocRootTags (entryMemoryWithCaller cm)
    types (args p len fmt) [] []

variable {cm : CallerMemory} {p : PtrVal} {len : UInt64} {fmt : Layout} {raw : Bytes}

theorem parameters (plain : PlainSlice (entryMemoryWithCaller cm) (p,len) raw)
    (check : checkValV2 (.slicePtr p len) slice = true) (fmt : Layout) :
    let st := Caller.start cm (seeds cm p len fmt)
    let vs := args p len fmt
    ∃ u t, tbRetagParamsLoop {} st (some 1) 1 types vs
        (vs.map (tbStampValFromRoots st.allocRootTags)) [] =
        .ok (u,[t,stamp fmt.keyWidth,stamp fmt.valueWidth]) ∧
      Preserve st u ∧ View u (.slicePtr p len) t raw ∧ Top u 1 [] := by
  let tags := seeds cm p len fmt
  let st := Caller.start cm tags
  have top : Top st 1 [] :=
    ⟨[],rfl,Nat.lt_succ_self 1,ReadTree.Every.nil,ReadTree.Every.nil⟩
  let t := tbStampValFromRoots st.allocRootTags (.slicePtr p len)
  have live : Shared st bytes (.slicePtr p len) t :=
    Caller.reference (lay := ⟨1,0⟩) rfl (Caller.resident_byte plain) tags
  let ⟨u,y,eq,pres,shared,frame⟩ := live.enter top
  have mem : u.mem = entryMemoryWithCaller cm :=
    pres.mem.trans (SharedBorrow.rooted_preserves cm).1
  have view : View u (.slicePtr p len) y raw := by
    refine ⟨⟨p,len,rfl,?_⟩,shared,check⟩
    rw [mem]
    exact plain
  refine ⟨u,y,?_,pres,view,frame⟩
  let stamps := [tbStampValFromRoots st.allocRootTags (optWidth fmt.keyWidth),
    tbStampValFromRoots st.allocRootTags (optWidth fmt.valueWidth)]
  change (match tbReborrowVal st (some 1) .fnEntry true slice (.slicePtr p len) t {} none [] [] with
    | .error k => Except.error k
    | .ok (z, tag) =>
      match tbRetagParamsLoop {} z (some 1) 2 [widthTy,widthTy]
          [optWidth fmt.keyWidth,optWidth fmt.valueWidth] stamps [] with
      | .error k => .error k
      | .ok (z', tags) => .ok (z', tag :: tags)) = _
  rw [eq]
  unfold stamps
  cases fmt.keyWidth <;> cases fmt.valueWidth <;> rfl

private theorem start_eq :
    initStateTbWith Insert.prog tbProgramMeta ⟨args p len fmt,cm⟩ =
      Caller.launch leafConstructorId leafConstructorBody cm types (args p len fmt)
        (seeds cm p len fmt) := rfl

theorem enter (valid : validCallerMemory cm = true)
    (plain : PlainSlice (entryMemoryWithCaller cm) (p,len) raw)
    (check : checkValV2 (.slicePtr p len) slice = true) (widths : WidthsOk fmt) :
    ∃ s t, initStateTbWith Insert.prog tbProgramMeta ⟨args p len fmt,cm⟩ =
      .ok ((source p len fmt t).initial s) ∧ View s (.slicePtr p len) t raw ∧
      Top s 1 [] ∧ s.callerMem = cm ∧ s.mem = entryMemoryWithCaller cm := by
  let m := entryMemoryWithCaller cm
  let vs := args p len fmt
  have matchArgs : checkArgsMatchV2 vs types = true := by
    change (checkValV2 (.slicePtr p len) slice && (checkValV2 (optWidth fmt.keyWidth) widthTy &&
      (checkValV2 (optWidth fmt.valueWidth) widthTy && true))) = true
    rw [check,widths.key,widths.val]
    rfl
  have refs : entryRefsValidTb {} m 1 types vs [] = true := by
    have ok : refsValidInMemTb m slice (.slicePtr p len) (lookupLocalFacts 1 [])
        (lookupPointeeSize 1 []) [] [] = .ok () := plain.valid
    dsimp only [entryRefsValidTb,tbRefsValidList,types,vs,args]
    rw [ok]
    cases fmt.keyWidth <;> cases fmt.valueWidth <;> rfl
  have safe : spansPairwiseDisjoint (tbEntryValueSpans {} m 1 types vs []) = true := by
    unfold vs args
    cases p with
    | mk id off w => cases id <;> cases fmt.keyWidth <;> cases fmt.valueWidth <;> rfl
  have heap : ownedTreeOkWithVTablesV2 [] m types vs = true := by
    unfold vs args
    cases p with
    | mk id off w => cases id <;> cases fmt.keyWidth <;> cases fmt.valueWidth <;> rfl
  let ⟨s,t,go,keep,view,top⟩ := parameters plain check fmt
  let ⟨mem,saved,_⟩ := SharedBorrow.rooted_preserves cm
  refine ⟨s,t,?_,view,top,keep.caller.trans saved,keep.mem.trans mem⟩
  rw [start_eq,Caller.launch_ok valid matchArgs refs heap safe go]
  rfl

end Search.MakeEntry
