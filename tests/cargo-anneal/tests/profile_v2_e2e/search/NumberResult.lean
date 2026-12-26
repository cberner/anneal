-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import ReadNumber
public import ReadExit
public import SearchResult
public import LeafFrame

@[expose] public section

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

variable {s z : StateTb} {x y : TbTagVal} {c : Op} {xs ys : Bytes}

theorem Op.fixed_push (kind : c.a.fixed = true)
    (l : View s c.a.args.query x xs) (r : View s c.key y ys)
    (below : Below s.nextFrameId s.tbState.frames) :
    ∃ u t v, Steps c.a.prog (c.borrowed s x y) (U64.beginCmp (c.cmp s t v) u) ∧
      Preserve s u ∧ Top u s.nextFrameId s.tbState.frames ∧
      View u c.a.args.query t xs ∧ View u c.key v ys := by
  let st := c.borrowed s x y
  have same : Stable s st := overlay _ _
  have arg : Params st [slice,slice] [c.a.args.query,c.key] [x,y] :=
    .shared (l.live.keep same.toPreserve) (.shared (r.live.keep same.toPreserve) .nil)
  have call : evalStepTbWith c.a.prog tbProgramMeta 0 st = continuing
      (enterCalleeTb tbProgramMeta c.a.prog c.caller c.a.link.rest st 20 body_20
        [(slice,c.a.args.query),(slice,c.key)] [x,y] (localPlace 17) (some 6)) := by
    unfold st Op.borrowed Op.atCall Op.caller Frame.positionId
    rw [kind]
    rfl
  let ⟨u, ts, step, pres, top, ready⟩ := direct (s := st) (p := c.a.prog)
    (id := 20) (body := body_20)
    (compareValid (l.keep same.toPreserve) (r.keep same.toPreserve)) below arg rfl rfl rfl call
  have keep := same.toPreserve.trans pres
  cases ready with
  | plain bad _ => cases bad
  | @shared _ _ t _ _ _ first more =>
    cases more with
    | plain bad _ => cases bad
    | @shared _ _ v _ _ _ second last =>
      cases last
      exact ⟨u, t, v, step, keep, top, l.retag keep.mem first, r.retag keep.mem second⟩

theorem Op.fixed_pop (kind : c.a.fixed = true) (keep : U64.Advance s z)
    (top : Top z s.nextFrameId s.tbState.frames) (t v : TbTagVal) (ord : OrderingVal) :
    ∃ u, Steps c.a.prog (U64.finished (c.cmp s t v) z ord) (c.final u ord) ∧
      U64.Progress s u := by
  let st := U64.finished (c.cmp s t v) z ord
  have eq : Stable z st := overlay _ _
  let slots := U64.exitSlots (c.cmp s t v) ord
  have ret : evalStepTbWithState c.a.prog tbProgramMeta 0 st =
      retDirect st s.nextFrameId slots c.a.link c.a.positionId 6 17 body_16.locals
        (c.ls unset unset) (c.ts .none .none) .ordering (.ordering ord) .none := by
    unfold st U64.finished Op.cmp Op.caller Frame.positionId
    rw [kind]
    rfl
  exact U64.pop (keep.trans (.preserve eq.toPreserve)) (eq.top top)
    (slots := slots) (tys := body_16.locals) (ls := c.ls unset unset) (ts := c.ts .none .none)
    (dst := 17) (ty := .ordering) (x := .ordering ord) (tag := .none)
    (fun _ => rfl) rfl (fun _ => rfl) rfl rfl rfl ret

theorem Op.fixed_compare (kind : c.a.fixed = true) (safe : U64.Safe s)
    (lx : xs.length = 8) (ly : ys.length = 8)
    (l : View s c.a.args.query c.a.args.queryTag xs) (r : View s c.key c.tag ys)
    (below : Below s.nextFrameId s.tbState.frames) :
    ∃ u, Steps c.a.prog (c.start s) (c.final u (order unsigned64 xs ys)) ∧ U64.Progress s u := by
  let ⟨z, t, v, prep, same, left, right⟩ := Op.prepare (c := c) l r
  have fresh : Below z.nextFrameId z.tbState.frames := by
    rw [same.frames]
    exact fun f hf => Nat.lt_of_lt_of_le (below f hf) same.next
  let ⟨w, i, j, start, keep, top, first, second⟩ := Op.fixed_push kind left right fresh
  have ready := ((U64.Progress.stable same).safe safe).enter keep top
  let ⟨u, run, after⟩ := U64.body (c := c.cmp z i j) ready top.below first second lx ly
  let ⟨out, resume, done⟩ := Op.fixed_pop kind ((U64.Advance.preserve keep).trans after.toAdvance)
    (after.top top) i j (order unsigned64 xs ys)
  exact ⟨out, Steps.thenDo prep (Steps.thenDo start (Steps.thenDo run resume)), (U64.Progress.stable same).trans done⟩

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

namespace U64
open Caller
open Anneal.Redb.Retained (boundary keyPositions)

variable {s u z : StateTb} {x : Invocation} {a : Frame}

/-- The query and all decoded keys are encodings of u64 values. -/
structure Words (x : Invocation) : Prop where
  query : x.query.length = 8
  stored : ∀ {i key}, readAt (keys x.rows) i = some key → key.length = 8

/-- For the normal fixed-width layout, key widths follow from decoding. -/
theorem Words.fixed (page : Represents x unsigned64) (query : x.query.length = 8)
    (width : x.fmt.keyWidth = some 8) : Words x := by
  refine ⟨query,?_⟩
  intro i key atKey
  let ⟨lo,hi,start,stop,_,bound,eq⟩ := key_interval page.decode atKey
  rw [eq,slice_size bound]
  unfold keyPositions boundary at start stop
  rw [width] at start stop
  dsimp only at start stop
  rw [← Option.some.inj start,← Option.some.inj stop,Nat.mul_succ,
    ← Nat.add_assoc,Nat.add_sub_cancel_left]

/-- Page facts needed while the comparison stack grows between probes. -/
structure Access (x : Invocation) (a : Frame) (s : StateTb) : Prop where
  image : Image s.mem x.aid x.off x.fmt x.raw (keys x.rows).length x.p x.len
  accessor : a.args.accessor = argument x.aid x.off
  table : Table s a.args.accessor x.raw
  inputs : Inputs s a.args (keys x.rows).length x.query
  fixed : a.fixed = true
  safe : Safe s

theorem Access.advance (h : Access x a s) (progress : Progress s u) : Access x a u := by
  have image := h.image.grow progress.grow
  refine ⟨image,h.accessor,h.table.grow progress.grow,⟨?_,h.inputs.live.grow progress.grow,
    h.inputs.query.grow progress.grow,progress.below h.inputs.below⟩,h.fixed,progress.safe h.safe⟩
  rw [h.accessor]
  exact image.header

theorem Access.sub (h : Access x a s) {b : Frame}
    (step : Stable s u) (pres : Preserve u z) (top : Top z u.nextFrameId u.tbState.frames)
    (ac : b.args.accessor = a.args.accessor) (kind : b.fixed = a.fixed)
    (input : Inputs z b.args (keys x.rows).length x.query) : Access x b z := by
  have grow := Grows.ofPreserve (step.toPreserve.trans pres)
  exact ⟨h.image.grow grow,ac.trans h.accessor,by rw [ac]; exact h.table.grow grow,
    input,kind.trans h.fixed,((Progress.stable step).safe h.safe).enter pres top⟩

def Access.ctx (h : Access x a s) : Context :=
  ⟨a,unsigned64,x.query,keys x.rows,h.inputs.header.fit,Progress s,
    fun st v t key => View st v t key ∧ key.length = 8⟩

theorem Access.count (h : Access x a s) : CountCall h.ctx := by
  intro u ready
  have now := (h.advance ready).inputs
  let ⟨v,run,keep⟩ := count_steps (a := a) now.header now.live now.below
  exact ⟨v,run,Progress.trans ready (.stable keep)⟩

theorem Access.calls (h : Access x a s) (page : Represents x unsigned64)
    (words : Words x) : Calls h.ctx := by
  constructor
  · intro u lo hi mid key ready low high upper atKey
    have now := h.advance ready
    have widths : Widths u.mem a.args.accessor x.fmt := by
      rw [h.accessor]
      exact now.image.widths
    have read : KeyRead u a (keys x.rows) x.query := key_read (a := a) (q := x.query) (leaf_keys page.decode now.table widths)
    let ⟨v,x',t,run,keep,view⟩ := read (b := a) (.refl u) rfl rfl rfl rfl
      now.inputs low high upper atKey
    exact ⟨v,x',t,run,Progress.trans ready (.stable keep),view,words.stored atKey⟩
  · intro u lo hi mid key v t ready _ _ _ view
    have now := h.advance ready
    let ⟨w,run,keep⟩ := Op.fixed_compare (c := ⟨a,lo,hi,mid,v,t⟩)
      h.fixed now.safe words.query view.2 now.inputs.query (ys := key) view.1 now.inputs.below
    exact ⟨w,run,Progress.trans ready keep⟩

theorem Access.position (h : Access x a s) (page : Represents x unsigned64)
    (words : Words x) :
    ∃ u, Steps a.prog (a.positionBegin s) (a.exit u (rank unsigned64 x.query (keys x.rows))) ∧
      Progress s u :=
  position_exact (h.calls page words) h.count (keys_sorted page.sorted) (Progress.refl s)

theorem position_pop (keep : Advance s z) (top : Top z s.nextFrameId s.tbState.frames)
    (a : Frame) (t v : TbTagVal) (r : Nat × Bool) (fit : r.1 ≤ 65535) :
    ∃ u, Steps a.prog ((a.sub s t v).exit z r) (a.positioned u r) ∧ Progress s u := by
  let st := (a.sub s t v).exit z r
  have eq : Stable z st := overlay _ _
  let slots := a.args.exitSlots r
  let ls := a.args.findLocals unset unset
  let ts := a.args.findTags .none .none
  have ret : evalStepTbWithState a.prog tbProgramMeta 0 st =
      retDirect st s.nextFrameId slots a.link a.findId 1 5 a.findBody.locals ls ts
        pair (pairVal r.1 r.2) pairTag := by
    unfold st Frame.exit Frame.sub Frame.suspendedFind Frame.positionId Frame.findId Frame.findBody
    dsimp only
    cases a.fixed <;> rfl
  exact U64.pop (keep.trans (.preserve eq.toPreserve)) (eq.top top)
    (slots := slots) (tys := a.findBody.locals) (ls := ls) (ts := ts)
    (dst := 5) (fun _ => rfl) (validPair fit _) (fun _ => by
      unfold Frame.findBody
      cases a.fixed <;> rfl) rfl rfl rfl ret

theorem Access.find (h : Access x a s) (page : Represents x unsigned64)
    (words : Words x) :
    ∃ u i, Steps a.prog (a.findBegin s) (a.returned u i) ∧ Progress s u ∧
      findKey unsigned64 x.query x.rows = some i ∧
      valueAt x.rows i = some (lookup unsigned64 x.query x.rows) := by
  let ⟨v,t,w,prep,pres,first,second⟩ := prepare_find (a := a) h.inputs
  let ⟨st,left,right,run,keep,top,args⟩ :=
    position_push (a := a) (h.inputs.keep pres) first second
  let b := a.sub v left right
  have next : Access x b st := h.sub pres keep top rfl rfl args
  have bound : PositionBoundary a next.ctx s (Progress s) := by
    refine ⟨rfl,⟨st,Steps.thenDo prep run,Progress.refl _⟩,?_⟩
    intro u r ready fit
    have same : Progress st u := ready
    let ⟨out,resume,back⟩ := U64.position_pop ((Advance.preserve keep).trans same.toAdvance)
      (same.top top) a left right r fit
    exact ⟨out,resume,(Progress.stable pres).trans back⟩
  exact find_key_exact (next.calls page words) next.count bound page.sorted rfl

end U64
end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

namespace U64
open Caller
open Anneal.MirSymExec.V2.ProgramExec (restored_entry)

theorem method : Method (entryProgForBody program 16) 16 body_16 .query :=
  ⟨rfl,rfl,rfl,fun _ _ _ _ _ => rfl⟩

theorem find_method : Method (entryProgForBody program 13) 13 body_13 .query :=
  ⟨rfl,rfl,rfl,fun _ _ _ _ _ => rfl⟩

abbrev source (id : Nat) (args : Args) : Frame :=
  ⟨id,true,⟨1,none,none,[]⟩,args⟩

variable {x : Invocation} {s u : StateTb} {val : Val}

theorem enter_search {id : Nat} {body : Body}
    (page : Represents x unsigned64) (selected : Method (entryProgForBody program id) id body .query)
    (valid : ValidEntryArgsTb body x.input) :
    ∃ s t w, initStateTbWith (entryProgForBody program id) tbProgramMeta x.input =
        .ok (atInput id body x.input.args s [t,w]) ∧
      Access x (source id (x.actual t w)) s ∧ Top s 1 [] ∧ s.callerMem = x.cm := by
  let ⟨s,t,w,start,ready,inp,_⟩ := page.begin selected valid
  refine ⟨s,t,w,start,⟨?_,rfl,ready.table page.image,inp,rfl,.start ready.top ?_⟩,
    ready.top,ready.caller⟩
  · rw [ready.mem]
    exact page.image
  · rw [ready.mem,ready.caller]
    exact restored_entry valid.1

end U64
open Caller

/-- The pinned u64 search returns the model's exact lower bound and hit
flag. Both integer decoding calls and their borrowed stack slots are
accounted for inside the operational proof. -/
theorem position_u64_exact (x : Invocation)
    (valid : ValidEntryArgsTb body_16 x.input) (page : Represents x unsigned64)
    (words : U64.Words x) :
    ∃ r : Nat × Bool, Returns (entryProgForBody program 16) x.input (pairVal r.1 r.2) ∧
      position unsigned64 x.query (keys x.rows) = some r ∧
      r = rank unsigned64 x.query (keys x.rows) := by
  let ⟨s,t,w,start,access,top,caller⟩ := U64.enter_search page U64.method valid
  let ⟨u,steps,progress⟩ := access.position page words
  let a := x.actual t w
  let r := rank unsigned64 x.query (keys x.rows)
  have same : Stable u ((U64.source 16 a).exit u r) := overlay _ _
  have keep := progress.trans (.stable same)
  refine ⟨r,?_,position_correct (keys_sorted page.sorted) access.inputs.header.fit x.query,rfl⟩
  exact U64.returns (input := x.input) start steps (keep.top top) (keep.safe access.safe)
    (keep.caller.trans caller) (a.exitSlots r) (fun _ => rfl) rfl

/-- The pinned u64 find_key returns precisely the index predicted by the
search model. The associated value agrees with ordered lookup. -/
theorem find_u64_exact (x : Invocation)
    (valid : ValidEntryArgsTb body_13 x.input) (page : Represents x unsigned64)
    (words : U64.Words x) :
    ∃ i : Option Nat, Returns (entryProgForBody program 13) x.input (.optionVal (i.map usize)) ∧
      findKey unsigned64 x.query x.rows = some i ∧
      valueAt x.rows i = some (lookup unsigned64 x.query x.rows) := by
  let ⟨s,t,w,start,access,top,caller⟩ := U64.enter_search page U64.find_method valid
  let ⟨u,i,steps,progress,model,result⟩ := access.find page words
  let a := x.actual t w
  have same : Stable u ((U64.source 13 a).returned u i) := overlay _ _
  have keep := progress.trans (.stable same)
  let slots := [live (.optionVal (i.map usize)),live a.accessor,live a.query,
    dead,dead,dead,dead,dead,dead,dead]
  refine ⟨i,U64.returns (input := x.input) start steps (keep.top top) (keep.safe access.safe)
    (keep.caller.trans caller) slots (fun _ => rfl) ?_,model,result⟩
  cases i <;> rfl

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

namespace NumericRegression
open Caller

-- In little-endian encoding, these two keys are in reverse bytewise
-- order. Looking up 255 needs two comparisons. The query itself aliases
-- the key in the page, so the second comparison reads it on both sides.
abbrev low : Bytes := [255,0,0,0,0,0,0,0]
abbrev high : Bytes := [0,1,0,0,0,0,0,0]
abbrev page : Bytes := [1,0,2,0] ++ low ++ high ++ [7,9]
abbrev ordinary : AllocByte := .init 0 none
abbrev lane (x : UInt8) : List AllocByte := [.init x none] ++ List.replicate 7 ordinary
abbrev allocation : Allocation :=
  ⟨1,3,.shared,lane 1 ++ lane 8 ++ lane 1 ++ lane 1 ++ [.init 56 (some 1)] ++
    List.replicate 7 (.init 0 (some 1)) ++ lane 22 ++ lane 2 ++
    page.map (fun b => .init b none),true⟩

abbrev sample : Invocation :=
  ⟨⟨[allocation]⟩,1,0,⟨some 1,56,.isize⟩,22,⟨some 1,60,.isize⟩,8,
    ⟨4096,by decide,some 8,some 1⟩,page,[(low,[7]),(high,[9])],low⟩

private noncomputable abbrev memory := entryMemoryWithCaller sample.cm

private theorem same {id : Nat} {a : Allocation} (eq : some 1 = some id)
    (find : findAllocation id memory.allocations = some a) : a = allocation := by
  cases eq
  exact (Option.some.inj (show some allocation = some a from find)).symm

private theorem data : Represents sample unsigned64 := by
  have base : SharedBorrow.InMemory memory 1 0 56 3 allocation :=
    ⟨rfl,rfl,by decide,rfl⟩
  have small : allocation.bytes.length < Nat.pow 2 64 := by decide
  have raw : PlainSlice memory (sample.p,sample.len) page := by
    refine ⟨rfl,rfl,?_⟩
    intro id a eq find
    rw [same eq find]
    rfl
  have query : PlainSlice memory (sample.q,sample.l) low := by
    refine ⟨rfl,rfl,?_⟩
    intro id a eq find
    rw [same eq find]
    rfl
  have ordered : Ascending unsigned64 sample.rows := by
    refine .cons ?_ (.cons (fun _ h => by cases h) .nil)
    intro y hy
    cases hy with
    | head => rfl
    | tail _ bad => cases bad
  refine ⟨?_,query,rfl,ordered⟩
  refine ⟨⟨rfl,?_,allocation,base,small,rfl,rfl⟩,
    ⟨rfl,?_,allocation,base,small,rfl,rfl⟩,⟨rfl,?_,allocation,base,small,rfl,rfl⟩,
    ⟨allocation,base,small,rfl,rfl⟩,?_,?_,raw,rfl,?_⟩
  · decide
  · decide
  · decide
  · intro w h
    change some 8 = some w at h
    cases h
    unfold Fits
    decide
  · decide
  · intro id a eq find
    rw [same eq find]
    exact small

/-- A nonempty fixed-width leaf exercising repeated stack promotion and
retirement, numeric order and an aliasing query. -/
theorem repeated_comparison :
    Returns (entryProgForBody program 16) sample.input (pairVal 0 true) ∧
    Returns (entryProgForBody program 13) sample.input (.optionVal (some (usize 0))) := by
  have words := U64.Words.fixed data rfl rfl
  let ⟨r,first,_,eq⟩ := position_u64_exact sample ⟨rfl,rfl,rfl,fun _ => rfl,rfl⟩ data words
  let ⟨i,second,idx,_⟩ := find_u64_exact sample ⟨rfl,rfl,rfl,fun _ => rfl,rfl⟩ data words
  have hit : some (some 0) = some i := idx
  rw [eq] at first
  rw [← Option.some.inj hit] at second
  exact ⟨first,second⟩

end NumericRegression
end Search
