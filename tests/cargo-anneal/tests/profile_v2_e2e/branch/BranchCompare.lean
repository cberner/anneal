-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchLoop
public import ReadNumber

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search



open Anneal.Redb.KeyOrder (unsigned64 byteSlices)

noncomputable abbrev Frame.ordering (a : Frame) : KeyOrder := if a.fixed then unsigned64 else byteSlices
abbrev Frame.cmpId (a : Frame) := if a.fixed then wordCmpId else sliceCmpId
noncomputable abbrev Frame.cmpBody (a : Frame) := if a.fixed then wordCmpBody else sliceCmpBody
noncomputable abbrev Frame.body (a : Frame) := if a.fixed then body_2 else body_1

/-- The call site after extracting the borrowed separator. The query
borrow was made before invoking key and is still live. -/
structure Comparison where
  a : Frame
  lo : Nat
  hi : Nat
  mid : Nat
  key : Val
  q : TbTagVal
  t : TbTagVal

namespace Comparison

abbrev locals (c : Comparison) (ord left right prev : LocalSlot) :=
  c.a.args.locals unset
    [word c.lo,word c.hi,dead,unit,unit,unset,dead,dead,word c.mid,dead,dead,
      ord,left,right,live c.key,prev,dead,dead,unset]

abbrev tags (c : Comparison) (left right : TbTagVal) :=
  [.none,c.a.args.accessorTag,c.a.args.queryTag] ++ List.replicate 12 .none ++
    [left,right,c.t] ++ List.replicate 43 .none

abbrev first (c : Comparison) (s : StateTb) :=
  c.a.link.atPc s c.a.id 6 0 (c.locals unset (live c.a.args.query) unset unset)
    (c.tags c.q .none)

abbrev invoke (c : Comparison) (s : StateTb) (t : TbTagVal) :=
  c.a.link.atPc s c.a.id 6 2 (c.locals unset (live c.a.args.query) (live c.key) dead)
    (c.tags c.q t)

abbrev caller (c : Comparison) :=
  c.a.link.frame c.a.id 6 2 (c.locals unset unset unset dead) (c.tags .none .none)

abbrev cmp (c : Comparison) (s : StateTb) (x y : TbTagVal) : Cmp :=
  ⟨c.a.entry,nextLink s c.caller c.a.link.rest 14 7,c.a.args.query,c.key,x,y⟩

abbrev start (c : Comparison) (s u : StateTb) (x y : TbTagVal) :=
  if c.a.fixed then U64.beginCmp (c.cmp s x y) u else (c.cmp s x y).point u 0 dead dead

abbrev stop (c : Comparison) (s u : StateTb) (x y : TbTagVal) (ord : OrderingVal) :=
  if c.a.fixed then U64.finished (c.cmp s x y) u ord
  else (c.cmp s x y).finished u ord 2 dead dead

abbrev done (c : Comparison) (s : StateTb) (ord : OrderingVal) :=
  c.a.compared s c.lo c.hi c.mid c.key c.t ord

variable {c : Comparison} {s z : StateTb} {t x y : TbTagVal} {q key : Bytes}

theorem borrowing (h : View s c.key c.t key) :
    ∃ u t, Steps c.a.prog (c.first s) (c.invoke u t) ∧ Stable s u ∧ View u c.key t key := by
  have ready : ∃ u t, Steps c.a.prog (c.first s)
      (c.a.link.atPc u c.a.id 6 1 (c.locals unset (live c.a.args.query) (live c.key) unset)
        (c.tags c.q t)) ∧ Stable s u ∧ Ref u bytes c.key t := by
    unfold first Frame.id
    cases c.a.fixed <;>
      exact borrow (ts' := c.tags c.q) h.ref rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u,t,step,keep,ref⟩ := ready
  refine ⟨u,t,Steps.thenDo step (Steps.one ?_),keep,h.retag keep.mem ref.live⟩
  unfold invoke Frame.id
  cases c.a.fixed <;> rfl

theorem push (left : View s c.a.args.query c.q q) (right : View s c.key t key)
    (below : Below s.nextFrameId s.tbState.frames) :
    ∃ u x y, Steps c.a.prog (c.invoke s t) (c.start s u x y) ∧ Preserve s u ∧
      Top u s.nextFrameId s.tbState.frames ∧ View u c.a.args.query x q ∧
      View u c.key y key := by
  let st := c.invoke s t
  have same : Stable s st := overlay _ _
  have params : Params st [slice,slice] [c.a.args.query,c.key] [c.q,t] :=
    .shared (left.live.keep same.toPreserve) (.shared (right.live.keep same.toPreserve) .nil)
  have call : evalStepTbWith c.a.prog tbProgramMeta 0 st = continuing
      (enterCalleeTb tbProgramMeta c.a.prog c.caller c.a.link.rest st c.a.cmpId c.a.cmpBody
        [(slice,c.a.args.query),(slice,c.key)] [c.q,t] (localPlace 14) (some 7)) := by
    unfold st invoke caller Frame.id Frame.cmpId Frame.cmpBody
    cases c.a.fixed <;> rfl
  let ⟨u,ts,step,pres,top,ready⟩ := direct (s := st) (p := c.a.prog)
    (id := c.a.cmpId) (body := c.a.cmpBody)
    (compareValid (left.keep same.toPreserve) (right.keep same.toPreserve)) below params rfl
    (by unfold Frame.cmpId Frame.cmpBody; cases c.a.fixed <;> rfl)
    (by unfold Frame.cmpBody; cases c.a.fixed <;> rfl) call
  have keep := same.toPreserve.trans pres
  cases ready with
  | plain bad _ => cases bad
  | @shared _ _ x _ _ _ first more =>
    cases more with
    | plain bad _ => cases bad
    | @shared _ _ y _ _ _ second last =>
      cases last
      refine ⟨u,x,y,?_,keep,top,left.retag keep.mem first,right.retag keep.mem second⟩
      unfold start
      unfold Frame.cmpId Frame.cmpBody at step
      cases eq : c.a.fixed <;> rw [eq] at step <;> exact step

theorem evaluate (safe : U64.Safe z) (below : Below z.nextFrameId z.tbState.frames)
    (left : View z c.a.args.query x q) (right : View z c.key y key)
    (width : c.a.fixed = true → q.length = 8 ∧ key.length = 8) (s : StateTb) :
    ∃ u, Steps c.a.prog (c.start s z x y) (c.stop s u x y (order c.a.ordering q key)) ∧
      U64.Progress z u := by
  unfold start stop Frame.ordering
  cases eq : c.a.fixed with
  | false =>
    let ⟨u,run,stable⟩ := byte_body (c := c.cmp s x y) left right below
    exact ⟨u,run,.stable stable⟩
  | true =>
    let ⟨lx,ly⟩ := width eq
    exact U64.body (c := c.cmp s x y) safe below left right lx ly

abbrev slots (c : Comparison) (s : StateTb) (x y : TbTagVal) (ord : OrderingVal) :=
  if c.a.fixed then U64.exitSlots (c.cmp s x y) ord
  else [live (.ordering ord),live c.a.args.query,live c.key,dead,dead]

theorem pop (keep : U64.Advance s z) (top : Top z s.nextFrameId s.tbState.frames)
    (c : Comparison) (x y : TbTagVal) (ord : OrderingVal) :
    ∃ u, Steps c.a.prog (c.stop s z x y ord) (c.done u ord) ∧ U64.Progress s u := by
  let st := c.stop s z x y ord
  have eq : Stable z st := by unfold st stop; cases c.a.fixed <;> exact overlay _ _
  let ls := c.locals unset unset unset dead
  let ts := c.tags .none .none
  have ret : evalStepTbWithState c.a.prog tbProgramMeta 0 st =
      retDirect st s.nextFrameId (c.slots s x y ord) c.a.link c.a.id 7 14 c.a.body.locals
        ls ts .ordering (.ordering ord) .none := by
    unfold st stop slots cmp caller Frame.id Frame.body
    cases c.a.fixed <;> rfl
  exact U64.pop (keep.trans (.preserve eq.toPreserve)) (eq.top top)
    (slots := c.slots s x y ord) (tys := c.a.body.locals) (ls := ls) (ts := ts)
    (dst := 14) (ty := .ordering) (x := .ordering ord) (tag := .none)
    (fun _ => by unfold slots; cases c.a.fixed <;> rfl) rfl
    (fun _ => by unfold Frame.body; cases c.a.fixed <;> rfl) rfl rfl rfl ret

theorem run (left : View s c.a.args.query c.q q) (right : View s c.key c.t key)
    (width : c.a.fixed = true → q.length = 8 ∧ key.length = 8)
    (safe : U64.Safe s) (below : Below s.nextFrameId s.tbState.frames) :
    ∃ u, Steps c.a.prog (c.first s) (c.done u (order c.a.ordering q key)) ∧
      U64.Progress s u := by
  let ⟨u,t,prep,keep,sep⟩ := borrowing (c := c) right
  have fresh := U64.Progress.stable keep
  let ⟨v,x,y,call,enter,top,l,r⟩ := push (c := c) (left.keep keep.toPreserve) sep
    (fresh.below below)
  let ⟨w,steps,after⟩ := evaluate (c := c) ((fresh.safe safe).enter enter top)
    top.below l r width u
  let ⟨z,resume,stay⟩ := pop ((U64.Advance.preserve enter).trans after.toAdvance)
    (after.top top) c x y (order c.a.ordering q key)
  exact ⟨z,Steps.thenDo prep (Steps.thenDo call (Steps.thenDo steps resume)),fresh.trans stay⟩

end Comparison
end Branch
