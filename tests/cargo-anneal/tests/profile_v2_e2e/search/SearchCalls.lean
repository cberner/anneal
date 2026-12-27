-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import SearchLoop

@[expose] public section

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Captured

abbrev Args.countTags (a : Args) (t : TbTagVal) :=
  [.none, a.accessorTag, a.queryTag, .none, .none, t] ++ List.replicate 46 .none

abbrev Frame.toCount (a : Frame) (s : StateTb) (t : TbTagVal) :=
  a.link.atPc s a.positionId 0 5 (a.args.initial (word 0) unset (live a.args.accessor))
    (a.args.countTags t)

abbrev Frame.suspendedCount (a : Frame) : FrameTb :=
  a.link.frame a.positionId 0 5 (a.args.initial (word 0) unset unset) a.args.tags

abbrev Frame.numLink (a : Frame) (s : StateTb) :=
  nextLink s a.suspendedCount a.link.rest 4 1

variable {a : Frame} {s : StateTb} {n : Nat} {t : TbTagVal}

theorem prepare_count (h : Ref s Anneal.Redb.LeafField.leaf a.args.accessor a.args.accessorTag) :
    ∃ u t, Steps a.prog (a.count s) (a.toCount u t) ∧ Stable s u ∧
      Ref u Anneal.Redb.LeafField.leaf a.args.accessor t := by
  unfold Frame.count Frame.toCount Frame.positionId
  cases a.fixed <;>
    exact borrow (ts' := a.args.countTags) h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl (fun _ => rfl) rfl

theorem count_push (h : Header s.mem a.args.accessor n) (live : Shared s Anneal.Redb.LeafField.leaf a.args.accessor t)
    (below : Below s.nextFrameId s.tbState.frames) :
    ∃ u tv, Steps a.prog (a.toCount s t)
        (numAt (a.numLink s) u a.args.accessor tv 0 unset) ∧ Preserve s u ∧
      Top u s.nextFrameId s.tbState.frames ∧ Shared u Anneal.Redb.LeafField.leaf a.args.accessor tv := by
  let st := a.toCount s t
  have same : Stable s st := overlay _ _
  have arg : Params st [accessor] [a.args.accessor] [t] := .shared (live.keep same.toPreserve) .nil
  have call : evalStepTbWith a.prog tbProgramMeta 0 st = continuing
      (enterCalleeTb tbProgramMeta a.prog a.suspendedCount a.link.rest st 23 body_23
        [(accessor,a.args.accessor)] [t] (localPlace 4) (some 1)) := by
    unfold st Frame.toCount Frame.suspendedCount Frame.positionId
    cases a.fixed <;> rfl
  let ⟨u, ts, step, pres, top, ready⟩ := direct (s := st) (p := a.prog) (id := 23) (body := body_23)
    h.call below arg rfl rfl rfl call
  cases ready with
  | shared inner more =>
    cases more
    exact ⟨u, _, step, same.toPreserve.trans pres, top, inner⟩
  | plain bad _ => cases bad

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Captured

variable {a : Frame} {s z : StateTb} {n : Nat} {t : TbTagVal}

noncomputable abbrev Frame.positionBody (a : Frame) := if a.fixed then body_16 else body_15

theorem count_pop (keep : Preserve s z) (top : Top z s.nextFrameId s.tbState.frames)
    (fit : n ≤ 65535) (a : Frame) (t : TbTagVal) :
    ∃ u, Steps a.prog (numAt (a.numLink s) z a.args.accessor t 1 (word n))
      (a.counted u n) ∧ Stable s u := by
  let st := numAt (a.numLink s) z a.args.accessor t 1 (word n)
  have eq : Stable z st := overlay _ _
  let slots := [word n, live a.args.accessor]
  let ls := a.args.initial (word 0) unset unset
  have ret : evalStepTbWithState a.prog tbProgramMeta 0 st =
      retDirect st s.nextFrameId slots a.link a.positionId 1 4 a.positionBody.locals ls
        a.args.tags uint (usize n) .none := by
    unfold st numAt Frame.numLink Frame.suspendedCount Frame.positionId Frame.positionBody
    cases a.fixed <;> rfl
  exact pop (keep.trans eq.toPreserve) (eq.top top)
    (slots := slots) (tys := a.positionBody.locals) (ls := ls) (ts := a.args.tags)
    (dst := 4) (fun _ => rfl) (small fit) (fun _ => by
      unfold Frame.positionBody
      cases a.fixed <;> rfl) rfl rfl rfl ret

theorem count_steps (h : Header s.mem a.args.accessor n)
    (live : Shared s Anneal.Redb.LeafField.leaf a.args.accessor a.args.accessorTag)
    (below : Below s.nextFrameId s.tbState.frames) :
    ∃ u, Steps a.prog (a.count s) (a.counted u n) ∧ Stable s u := by
  let ⟨u, t, prepare, same, ref⟩ := prepare_count (a := a) (h.ref live)
  have bounds : Below u.nextFrameId u.tbState.frames := by
    rw [same.frames]
    exact fun f hf => Nat.lt_of_lt_of_le (below f hf) same.next
  let ⟨v, t', pushRun, pres, top, inner⟩ := count_push (a := a) (h.keep same.toPreserve) ref.live bounds
  let ⟨w, run, after⟩ := num_pairs a.entry (a.numLink u) ((h.keep same.toPreserve).keep pres) inner
  let ⟨z, finish, final⟩ := count_pop (pres.trans after.toPreserve) (after.top top) h.fit a t'
  exact ⟨z, Steps.thenDo prepare (Steps.thenDo pushRun (Steps.thenDo run finish)), same.trans final⟩

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

structure Inputs (s : StateTb) (a : Args) (n : Nat) (q : Bytes) : Prop where
  header : Header s.mem a.accessor n
  live : Shared s Anneal.Redb.LeafField.leaf a.accessor a.accessorTag
  query : View s a.query a.queryTag q
  below : Below s.nextFrameId s.tbState.frames

variable {s u : StateTb} {v : Val} {t t' : TbTagVal} {xs : Bytes} {n : Nat} {a : Args}

theorem Inputs.keep (h : Inputs s a n xs) (pres : Stable s u) : Inputs u a n xs := by
  refine ⟨h.header.keep pres.toPreserve, h.live.keep pres.toPreserve,
    h.query.keep pres.toPreserve, ?_⟩
  rw [pres.frames]
  exact fun f hf => Nat.lt_of_lt_of_le (h.below f hf) pres.next

theorem InputValid {x : Val} (h : Header s.mem x n) (q : View s v t xs) :
    Valid s.mem [(accessor,x),(slice,v)] [accessor,slice] [x,v] := by
  let ⟨aid, off, _, shape, _⟩ := h.count
  let ⟨p, len, shape', plain⟩ := q.data
  subst x v
  have input : ∃ ys, ownedRootsListWithVTablesV2 [] s.mem
      [slice] [.slicePtr p len] = some (embeddedRootsV2 ys) := by
    cases p with
    | mk addr _ _ => cases addr with
      | none => exact ⟨[],rfl⟩
      | some id => exact ⟨[(false,id,0,0)],rfl⟩
  let ⟨ys, shared⟩ := input
  refine ⟨rfl, rfl, ?_, Anneal.Redb.LeafHeader.accessor_refs h.nested ys shared rfl ?_,
    Anneal.Redb.LeafHeader.accessor_owned ys shared, ?_⟩
  · change (true && (checkValV2 (.slicePtr p len) slice && true)) = true
    rw [q.check]
    rfl
  · have ok : refsValidInMemTb s.mem accessor (argument aid off) (lookupLocalFacts 1 [])
        (lookupPointeeSize 1 []) [] [] = .ok () := h.valid
    have yes : refsValidInMemTb s.mem slice (.slicePtr p len) (lookupLocalFacts (1+1) [])
        (lookupPointeeSize (1+1) []) [] [] = .ok () := plain.valid
    dsimp only [tbRefsValidList]
    rw [ok, h.nested, yes]
    rfl
  · apply Anneal.Redb.LeafHeader.accessor_disjoint h.nested
    cases p with
    | mk addr _ _ => cases addr <;> intro _ <;> exact ⟨rfl,rfl⟩

def captured (a : Frame) (s : StateTb) (ord : KeyOrder) (q : Bytes) (ks : List Bytes)
    (fit : ks.length ≤ 65535) : Context :=
  ⟨a, ord, q, ks, fit, Stable s, View⟩

theorem count_ready {frame : Frame} {keys : List Bytes}
    (h : Inputs s frame.args keys.length xs) (ord : KeyOrder) :
    CountCall (captured frame s ord xs keys h.header.fit) := by
  intro u ok
  have input := h.keep ok
  let ⟨v, run, pres⟩ := count_steps (a := frame) input.header input.live input.below
  exact ⟨v, run, Stable.trans ok pres⟩

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

abbrev Args.findLocals (a : Args) (x y : LocalSlot) :=
  [unset, live a.accessor, live a.query, dead, dead, unset, x, y, dead, dead]

abbrev Args.findTags (a : Args) (t v : TbTagVal) :=
  [.none, a.accessorTag, a.queryTag, .none, .none, .none, t, v, .none, .none]

abbrev Frame.activated (a : Frame) (s : StateTb) :=
  a.link.atPc s a.findId 0 2 (a.args.findLocals unset dead) (a.args.findTags .none .none)

abbrev Frame.oneRef (a : Frame) (s : StateTb) (t : TbTagVal) (pc : Nat) (y : LocalSlot) :=
  a.link.atPc s a.findId 0 pc (a.args.findLocals (live a.args.accessor) y)
    (a.args.findTags t .none)

abbrev Frame.toPosition (a : Frame) (s : StateTb) (t v : TbTagVal) :=
  a.link.atPc s a.findId 0 5 (a.args.findLocals (live a.args.accessor) (live a.args.query))
    (a.args.findTags t v)

abbrev Frame.suspendedFind (a : Frame) : FrameTb :=
  a.link.frame a.findId 0 5 (a.args.findLocals unset unset) (a.args.findTags .none .none)

abbrev Frame.sub (a : Frame) (s : StateTb) (t v : TbTagVal) : Frame :=
  ⟨a.entry, a.fixed, nextLink s a.suspendedFind a.link.rest 5 1,
    { a.args with accessorTag := t, queryTag := v }⟩

variable {a : Frame} {s u : StateTb} {n : Nat} {q : Bytes} {t v : TbTagVal}

theorem activate (a : Frame) (s : StateTb) :
    Steps a.prog (a.findBegin s) (a.activated s) := by
  unfold Frame.findBegin Frame.activated Frame.findId
  cases a.fixed <;> exact Steps.move rfl (Steps.one rfl)

theorem borrow_accessor (h : Ref s Anneal.Redb.LeafField.leaf a.args.accessor a.args.accessorTag) :
    ∃ u t, Steps a.prog (a.activated s) (a.oneRef u t 3 dead) ∧
      Stable s u ∧ Ref u Anneal.Redb.LeafField.leaf a.args.accessor t := by
  unfold Frame.activated Frame.oneRef Frame.findId
  cases a.fixed <;>
    exact borrow (ts' := fun t => a.args.findTags t .none) h rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl (fun _ => rfl) rfl

theorem borrow_query (t : TbTagVal) (h : Ref s bytes a.args.query a.args.queryTag) :
    ∃ u v, Steps a.prog (a.oneRef s t 3 dead) (a.toPosition u t v) ∧
      Stable s u ∧ Ref u bytes a.args.query v := by
  have progress : Steps a.prog (a.oneRef s t 3 dead) (a.oneRef s t 4 unset) := by
    unfold Frame.oneRef Frame.findId
    cases a.fixed <;> exact Steps.one rfl
  have next : ∃ u v, Steps a.prog (a.oneRef s t 4 unset) (a.toPosition u t v) ∧
      Stable s u ∧ Ref u bytes a.args.query v := by
    unfold Frame.oneRef Frame.toPosition Frame.findId
    cases a.fixed <;>
      exact borrow (ts' := a.args.findTags t) h rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u, v, run, pres, ref⟩ := next
  exact ⟨u, v, Steps.thenDo progress run, pres, ref⟩

theorem prepare_find (h : Inputs s a.args n q) :
    ∃ u t v, Steps a.prog (a.findBegin s) (a.toPosition u t v) ∧ Stable s u ∧
      Shared u Anneal.Redb.LeafField.leaf a.args.accessor t ∧ Shared u bytes a.args.query v := by
  let ⟨z, t, one, pres, r⟩ := borrow_accessor (a := a) (h.header.ref h.live)
  let ⟨u, v, two, last, r'⟩ := borrow_query (a := a) t (h.keep pres).query.ref
  exact ⟨u, t, v, Steps.thenDo (activate _ _) (Steps.thenDo one two), pres.trans last,
    r.live.keep last.toPreserve, r'.live⟩

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

variable {a : Frame} {s u : StateTb} {n : Nat} {q : Bytes} {t v : TbTagVal}

private theorem assembled (a : Frame) (s u : StateTb) (t v : TbTagVal) :
    (nextLink s a.suspendedFind a.link.rest 5 1).atPc u a.positionId 0 0
      (initLocalsLoop a.positionBody a.args.inputs 0 a.positionBody.locals)
      (tbInitCallLocalTags a.positionBody.argumentCount [t,v] 0 a.positionBody.locals) =
        (a.sub s t v).positionBegin u := by
  unfold Frame.positionBegin Frame.positionBody Frame.sub Frame.positionId
  dsimp only
  cases a.fixed with
  | false =>
    change (nextLink s a.suspendedFind a.link.rest 5 1).atPc u 15 0 0
      (initLocalsLoop body_15 a.args.inputs 0 body_15.locals)
      (tbInitCallLocalTags body_15.argumentCount [t,v] 0 body_15.locals) = _
    rw [init3]
    rfl
  | true =>
    change (nextLink s a.suspendedFind a.link.rest 5 1).atPc u 16 0 0
      (initLocalsLoop body_16 a.args.inputs 0 body_16.locals)
      (tbInitCallLocalTags body_16.argumentCount [t,v] 0 body_16.locals) = _
    rw [init4]
    rfl

theorem position_push (h : Inputs s a.args n q) (first : Shared s Anneal.Redb.LeafField.leaf a.args.accessor t)
    (second : Shared s bytes a.args.query v) :
    ∃ u t' v', Steps a.prog (a.toPosition s t v) ((a.sub s t' v').positionBegin u) ∧
      Preserve s u ∧ Top u s.nextFrameId s.tbState.frames ∧ Inputs u (a.sub s t' v').args n q := by
  let st := a.toPosition s t v
  have same : Stable s st := overlay _ _
  have arg : Params st [accessor,slice] a.args.inputs [t,v] :=
    .shared (first.keep same.toPreserve) (.shared (second.keep same.toPreserve) .nil)
  have call : evalStepTbWith a.prog tbProgramMeta 0 st = continuing
      (enterCalleeTb tbProgramMeta a.prog a.suspendedFind a.link.rest st a.positionId a.positionBody
        [(accessor,a.args.accessor),(slice,a.args.query)] [t,v] (localPlace 5) (some 1)) := by
    unfold st Frame.toPosition Frame.suspendedFind Frame.findId Frame.positionId Frame.positionBody
    cases a.fixed <;> rfl
  have md : lookupBodyTbMeta a.positionId a.positionBody.tbMeta tbProgramMeta.bodyMeta = {} := by
    unfold Frame.positionId Frame.positionBody
    cases a.fixed <;> rfl
  have formal : (a.positionBody.locals.drop 1).take a.positionBody.argumentCount =
      [accessor, slice] := by
    unfold Frame.positionBody
    cases a.fixed <;> rfl
  let ⟨u, ts, step, pres, top, ready⟩ := direct (s := st) (p := a.prog)
    (InputValid h.header (h.query.keep same.toPreserve)) h.below arg rfl md formal call
  have keep := same.toPreserve.trans pres
  cases ready with
  | plain bad _ => cases bad
  | @shared _ _ t' _ _ _ inner more =>
    cases more with
    | plain bad _ => cases bad
    | @shared _ _ v' _ _ _ inner' last =>
      cases last
      have built := assembled a s u t' v'
      refine ⟨u, t', v', ?_, keep, top, h.header.keep keep, inner, h.query.retag keep.mem inner',
        top.below⟩
      rw [← built]
      exact step

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

variable {a : Frame} {s z u : StateTb} {q : Bytes} {t v : TbTagVal}

noncomputable abbrev Frame.findBody (a : Frame) := if a.fixed then body_13 else body_12

abbrev Args.exitSlots (a : Args) (r : Nat × Bool) :=
  a.locals (live (pairVal r.1 r.2))
    [dead, dead, dead, dead, unit, dead, dead, dead, dead, dead, dead,
     dead, dead, dead, dead, dead, dead, unset, dead, unset, dead, dead, unset]

theorem position_pop (keep : Preserve s z) (top : Top z s.nextFrameId s.tbState.frames)
    (a : Frame) (t v : TbTagVal) (r : Nat × Bool) (fit : r.1 ≤ 65535) :
    ∃ u, Steps a.prog ((a.sub s t v).exit z r) (a.positioned u r) ∧ Stable s u := by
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
  exact pop (keep.trans eq.toPreserve) (eq.top top)
    (slots := slots) (tys := a.findBody.locals) (ls := ls) (ts := ts)
    (dst := 5) (fun _ => rfl) (validPair fit _) (fun _ => by
      unfold Frame.findBody
      cases a.fixed <;> rfl) rfl rfl rfl ret

def BodyCalls (s : StateTb) (a : Frame) (ord : KeyOrder) (q : Bytes) (ks : List Bytes) : Prop :=
  ∀ (b : Frame) (st : StateTb), Preserve s st → b.fixed = a.fixed → b.entry = a.entry →
    b.args.accessor = a.args.accessor → b.args.query = a.args.query →
    ∀ (inp : Inputs st b.args ks.length q), Calls (captured b st ord q ks inp.header.fit)

theorem find_from_calls {ord : KeyOrder} {xs : List Entry}
    (sorted : Ascending ord xs)
    (h : Inputs s a.args (keys xs).length q) (calls : BodyCalls s a ord q (keys xs)) :
    ∃ u i, Steps a.prog (a.findBegin s) (a.returned u i) ∧ Stable s u ∧
      findKey ord q xs = some i ∧ valueAt xs i = some (lookup ord q xs) := by
  let ⟨v, t, w, prep, pres, first, second⟩ := prepare_find (a := a) h
  let ⟨st, left, right, run, keep, top, args⟩ :=
    position_push (a := a) (h.keep pres) first second
  let b := a.sub v left right
  have spec := calls b st (pres.toPreserve.trans keep) rfl rfl rfl rfl args
  have bound : PositionBoundary a (captured b st ord q (keys xs) args.header.fit) s (Stable s) := by
    refine ⟨rfl, ⟨st, Steps.thenDo prep run, Stable.refl _⟩, ?_⟩
    intro u r stable fit
    have same : Stable st u := stable
    let ⟨out, resume, back⟩ := position_pop (keep.trans same.toPreserve) (same.top top)
      a left right r fit
    exact ⟨out, resume, pres.trans back⟩
  exact find_key_exact spec (count_ready (frame := b) (keys := keys xs) args ord)
    bound sorted rfl

end Search
