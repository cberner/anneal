-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import SearchCalls
public import ReadCompare

@[expose] public section

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

structure Op where
  a : Frame
  lo : Nat
  hi : Nat
  mid : Nat
  key : Val
  tag : TbTagVal

abbrev Op.ls (c : Op) (l r : LocalSlot) :=
  c.a.args.locals unset
    [word c.lo, word c.hi, dead, unit, unit, unset, dead, dead, word c.mid, dead, dead,
     live c.key, dead, dead, unset, l, r, unset, dead, unset, dead, dead, unset]

abbrev Op.ts (c : Op) (x y : TbTagVal) :=
  [.none, c.a.args.accessorTag, c.a.args.queryTag] ++ List.replicate 11 .none ++
    [c.tag, .none, .none, .none, x, y] ++ List.replicate 32 .none

abbrev Op.atCall (c : Op) (s : StateTb) (i : Nat) (l r : LocalSlot) (x y : TbTagVal) :=
  c.a.link.atPc s c.a.positionId 5 i (c.ls l r) (c.ts x y)

abbrev Op.borrowed (c : Op) (s : StateTb) (x y : TbTagVal) :=
  c.atCall s 7 (live c.a.args.query) (live c.key) x y

abbrev Op.start (c : Op) (s : StateTb) :=
  c.a.key s c.lo c.hi c.mid c.key c.tag

abbrev Op.final (c : Op) (s : StateTb) (ord : OrderingVal) :=
  c.a.compared s c.lo c.hi c.mid c.key c.tag ord

abbrev Op.caller (c : Op) :=
  c.a.link.frame c.a.positionId 5 7 (c.ls unset unset) (c.ts .none .none)

abbrev Op.cmp (c : Op) (s : StateTb) (x y : TbTagVal) : Cmp :=
  ⟨c.a.entry, nextLink s c.caller c.a.link.rest 17 6, c.a.args.query, c.key, x, y⟩

variable {s : StateTb} {x y : TbTagVal} {c : Op} {xs ys : Bytes}

theorem Op.query (h : Ref s bytes c.a.args.query c.a.args.queryTag) :
    ∃ u x, Steps c.a.prog (c.start s)
      (c.atCall u 5 (live c.a.args.query) dead x .none) ∧ Stable s u ∧
      Ref u bytes c.a.args.query x := by
  have ready : Steps c.a.prog (c.start s) (c.atCall s 4 unset dead .none .none) := by
    unfold Op.start Frame.key Op.atCall Frame.positionId
    cases c.a.fixed <;> exact Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.one rfl)))
  have next : ∃ u x, Steps c.a.prog (c.atCall s 4 unset dead .none .none)
      (c.atCall u 5 (live c.a.args.query) dead x .none) ∧ Stable s u ∧
      Ref u bytes c.a.args.query x := by
    unfold Op.atCall Frame.positionId
    cases c.a.fixed <;>
      exact borrow (ts' := fun x => c.ts x .none) h rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u, t, run, keep, ref⟩ := next
  exact ⟨u, t, Steps.thenDo ready run, keep, ref⟩

theorem Op.right (x : TbTagVal) (h : Ref s bytes c.key c.tag) :
    ∃ u y, Steps c.a.prog (c.atCall s 5 (live c.a.args.query) dead x .none)
      (c.borrowed u x y) ∧ Stable s u ∧ Ref u bytes c.key y := by
  have ready : Steps c.a.prog (c.atCall s 5 (live c.a.args.query) dead x .none)
      (c.atCall s 6 (live c.a.args.query) unset x .none) := by
    unfold Op.atCall Frame.positionId
    cases c.a.fixed <;> exact Steps.one rfl
  have next : ∃ u y, Steps c.a.prog (c.atCall s 6 (live c.a.args.query) unset x .none)
      (c.borrowed u x y) ∧ Stable s u ∧ Ref u bytes c.key y := by
    unfold Op.borrowed Op.atCall Frame.positionId
    cases c.a.fixed <;>
      exact borrow (ts' := c.ts x) h rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u, t, run, keep, ref⟩ := next
  exact ⟨u, t, Steps.thenDo ready run, keep, ref⟩

theorem Op.prepare (l : View s c.a.args.query c.a.args.queryTag xs)
    (r : View s c.key c.tag ys) :
    ∃ u x y, Steps c.a.prog (c.start s) (c.borrowed u x y) ∧ Stable s u ∧
      View u c.a.args.query x xs ∧ View u c.key y ys := by
  let ⟨u, t, go, pres, lt⟩ := Op.query (c := c) l.ref
  let ⟨z, w, ready, keep, rt⟩ := Op.right (c := c) t (r.keep pres.toPreserve).ref
  have same := pres.trans keep
  exact ⟨z, t, w, Steps.thenDo go ready, same, l.retag same.mem (lt.live.keep keep.toPreserve),
    r.retag same.mem rt.live⟩

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

variable {s z : StateTb} {x y : TbTagVal} {c : Op} {xs ys : Bytes}

theorem Op.bytes_push (kind : c.a.fixed = false)
    (l : View s c.a.args.query x xs) (r : View s c.key y ys)
    (below : Below s.nextFrameId s.tbState.frames) :
    ∃ u t v, Steps c.a.prog (c.borrowed s x y) ((c.cmp s t v).point u 0 dead dead) ∧
      Preserve s u ∧ Top u s.nextFrameId s.tbState.frames ∧
      View u c.a.args.query t xs ∧ View u c.key v ys := by
  let st := c.borrowed s x y
  have same : Stable s st := overlay _ _
  have arg : Params st [slice,slice] [c.a.args.query,c.key] [x,y] :=
    .shared (l.live.keep same.toPreserve) (.shared (r.live.keep same.toPreserve) .nil)
  have call : evalStepTbWith c.a.prog tbProgramMeta 0 st = continuing
      (enterCalleeTb tbProgramMeta c.a.prog c.caller c.a.link.rest st 19 body_19
        [(slice,c.a.args.query),(slice,c.key)] [x,y] (localPlace 17) (some 6)) := by
    unfold st Op.borrowed Op.atCall Op.caller Frame.positionId
    rw [kind]
    rfl
  let ⟨u, ts, step, pres, top, ready⟩ := direct (s := st) (p := c.a.prog)
    (id := 19) (body := body_19)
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

theorem Op.bytes_pop (kind : c.a.fixed = false) (keep : Preserve s z)
    (top : Top z s.nextFrameId s.tbState.frames) (t v : TbTagVal) (ord : OrderingVal) :
    ∃ u, Steps c.a.prog ((c.cmp s t v).finished z ord 2 dead dead) (c.final u ord) ∧
      Stable s u := by
  let st := (c.cmp s t v).finished z ord 2 dead dead
  have eq : Stable z st := overlay _ _
  let slots := [live (.ordering ord), live c.a.args.query, live c.key, dead, dead]
  have ret : evalStepTbWithState c.a.prog tbProgramMeta 0 st =
      retDirect st s.nextFrameId slots c.a.link c.a.positionId 6 17 body_15.locals
        (c.ls unset unset) (c.ts .none .none) .ordering (.ordering ord) .none := by
    unfold st Cmp.finished Op.cmp Op.caller Frame.positionId
    rw [kind]
    rfl
  exact Anneal.MirWp.Borrowed.pop (keep.trans eq.toPreserve) (eq.top top)
    (slots := slots) (tys := body_15.locals) (ls := c.ls unset unset) (ts := c.ts .none .none)
    (dst := 17) (ty := .ordering) (x := .ordering ord) (tag := .none)
    (fun _ => rfl) rfl (fun _ => rfl) rfl rfl rfl ret

theorem Op.bytes_compare (kind : c.a.fixed = false)
    (l : View s c.a.args.query c.a.args.queryTag xs) (r : View s c.key c.tag ys)
    (below : Below s.nextFrameId s.tbState.frames) :
    ∃ u, Steps c.a.prog (c.start s) (c.final u (order byteSlices xs ys)) ∧ Stable s u := by
  let ⟨z, t, v, prep, same, left, right⟩ := Op.prepare (c := c) l r
  have fresh : Below z.nextFrameId z.tbState.frames := by
    rw [same.frames]
    exact fun f hf => Nat.lt_of_lt_of_le (below f hf) same.next
  let ⟨w, i, j, start, keep, top, first, second⟩ := Op.bytes_push kind left right fresh
  let ⟨u, run, after⟩ := byte_body (c := c.cmp z i j) first second top.below
  let ⟨out, resume, done⟩ := Op.bytes_pop kind (keep.trans after.toPreserve)
    (after.top top) i j (order byteSlices xs ys)
  exact ⟨out, Steps.thenDo prep (Steps.thenDo start (Steps.thenDo run resume)), same.trans done⟩

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

def KeyRead (s : StateTb) (a : Frame) (ks : List Bytes) (q : Bytes) : Prop :=
  ∀ {u : StateTb} {b : Frame} {lo hi mid : Nat} {key : Bytes},
    Preserve s u → b.fixed = a.fixed → b.entry = a.entry →
    b.args.accessor = a.args.accessor → b.args.query = a.args.query →
    Inputs u b.args ks.length q → lo ≤ mid → mid < hi → hi ≤ ks.length →
    readAt ks mid = some key →
      ∃ z v t, Steps b.prog (b.probe u lo hi mid) (b.key z lo hi mid v t) ∧
        Stable u z ∧ View z v t key

variable {s : StateTb} {a : Frame} {ks : List Bytes} {q : Bytes}

theorem byte_calls (kind : a.fixed = false) (readKeys : KeyRead s a ks q) :
    BodyCalls s a byteSlices q ks := by
  intro b u pres k e x y inp
  constructor
  · intro z lo hi mid key ready low high upper atKey
    have before : Stable u z := ready
    let ⟨w, v, t, run, keep, view⟩ := readKeys (b := b) (pres.trans before.toPreserve)
      k e x y (inp.keep before) low high upper atKey
    exact ⟨w, v, t, run, before.trans keep, view⟩
  · intro z lo hi mid key v t ready _ _ _ view
    have before : Stable u z := ready
    let now := inp.keep before
    let ⟨w, run, keep⟩ := Op.bytes_compare (c := ⟨b,lo,hi,mid,v,t⟩)
      (k.trans kind) now.query (ys := key) view now.below
    exact ⟨w, run, before.trans keep⟩

theorem bytes_position (kind : a.fixed = false) (readKeys : KeyRead s a ks q)
    (h : Inputs s a.args ks.length q) (sorted : Sorted byteSlices ks) :
    ∃ u, Steps a.prog (a.positionBegin s) (a.exit u (rank byteSlices q ks)) ∧ Stable s u := by
  have spec := byte_calls kind readKeys a s (.refl s) rfl rfl rfl rfl h
  exact position_exact spec (count_ready (frame := a) (keys := ks) h byteSlices)
    sorted (Stable.refl s)

theorem bytes_find_key {xs : List Entry}
    (sorted : Ascending byteSlices xs)
    (kind : a.fixed = false) (readKeys : KeyRead s a (keys xs) q)
    (h : Inputs s a.args (keys xs).length q) :
    ∃ u i, Steps a.prog (a.findBegin s) (a.returned u i) ∧ Stable s u ∧
      findKey byteSlices q xs = some i ∧ valueAt xs i = some (lookup byteSlices q xs) :=
  find_from_calls sorted h (byte_calls kind readKeys)

end Search
