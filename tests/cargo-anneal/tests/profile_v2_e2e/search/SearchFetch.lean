-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import SearchCompare
public import ReadReturn

@[expose] public section

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

abbrev Key.slots (b : Key) (x z : LocalSlot) :=
  [x, live b.ac, word b.i, dead, dead, dead, dead, dead, dead, dead, dead, dead, dead, dead, dead, z]

abbrev Key.tags (b : Key) (x z : TbTagVal) :=
  [x, b.t] ++ List.replicate 13 .none ++ [z]

abbrev Key.begin (b : Key) (s : StateTb) :=
  b.k.atPc s 24 0 0 (b.slots unset unset) (b.tags .none .none)

abbrev Key.done (b : Key) (s : StateTb) (x z : Val) (t w : TbTagVal) :=
  b.k.atPc s 24 5 6 (b.slots (live x) (live z)) (b.tags t w)

structure Probe where
  a : Frame
  lo : Nat
  hi : Nat
  mid : Nat

abbrev Probe.ls (c : Probe) (x y : LocalSlot) :=
  c.a.args.locals unset
    [word c.lo, word c.hi, dead, unit, unit, unset, dead, dead, word c.mid, dead, dead,
     unset, x, y, dead, dead, dead, unset, dead, unset, dead, dead, unset]

abbrev Probe.ts (c : Probe) (x : TbTagVal) :=
  [.none, c.a.args.accessorTag, c.a.args.queryTag] ++ List.replicate 12 .none ++
    [x] ++ List.replicate 36 .none

abbrev Probe.input (c : Probe) (s : StateTb) :=
  c.a.probe s c.lo c.hi c.mid

abbrev Probe.pc (c : Probe) (s : StateTb) (i : Nat) (x y : LocalSlot) (t : TbTagVal) :=
  c.a.link.atPc s c.a.positionId 4 i (c.ls x y) (c.ts t)

abbrev Probe.call (c : Probe) (s : StateTb) (t : TbTagVal) :=
  c.pc s 7 (live c.a.args.accessor) (word c.mid) t

abbrev Probe.caller (c : Probe) :=
  c.a.link.frame c.a.positionId 4 7 (c.ls unset unset) (c.ts .none)

abbrev Probe.body (c : Probe) (s : StateTb) (t : TbTagVal) : Key :=
  ⟨c.a.entry, nextLink s c.caller c.a.link.rest 14 5, c.a.args.accessor, t, c.mid⟩

abbrev Probe.output (c : Probe) (s : StateTb) (v : Val) (t : TbTagVal) :=
  c.a.key s c.lo c.hi c.mid v t

variable {s : StateTb} {c : Probe} {t : TbTagVal} {n : Nat}

theorem Probe.prepare (h : Ref s Anneal.Redb.LeafField.leaf c.a.args.accessor c.a.args.accessorTag)
    (fit : c.mid ≤ 65535) :
    ∃ u t, Steps c.a.prog (c.input s) (c.call u t) ∧ Stable s u ∧
      Shared u Anneal.Redb.LeafField.leaf c.a.args.accessor t := by
  have ready : Steps c.a.prog (c.input s) (c.pc s 4 unset dead .none) := by
    unfold Probe.input Frame.probe Probe.pc Frame.positionId
    cases c.a.fixed <;> exact Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.one rfl)))
  have next : ∃ u x, Steps c.a.prog (c.pc s 4 unset dead .none)
      (c.pc u 5 (live c.a.args.accessor) dead x) ∧ Stable s u ∧
      Ref u Anneal.Redb.LeafField.leaf c.a.args.accessor x := by
    unfold Probe.pc Frame.positionId
    cases c.a.fixed <;>
      exact borrow (ts' := c.ts) h rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u, x, run, keep, ref⟩ := next
  have last : Steps c.a.prog (c.pc u 5 (live c.a.args.accessor) dead x) (c.call u x) := by
    unfold Probe.call Probe.pc Frame.positionId
    cases c.a.fixed <;> exact Steps.move rfl (Steps.one
      (assignAt rfl rfl rfl rfl rfl rfl rfl (small fit) rfl rfl rfl rfl))
  exact ⟨u, x, Steps.thenDo ready (Steps.thenDo run last), keep, ref.live⟩

theorem Probe.push (h : Header s.mem c.a.args.accessor n) (live : Shared s Anneal.Redb.LeafField.leaf c.a.args.accessor t)
    (fit : c.mid ≤ 65535) (below : Below s.nextFrameId s.tbState.frames) :
    ∃ u v, Steps c.a.prog (c.call s t) ((c.body s v).begin u) ∧
      Preserve s u ∧ Top u s.nextFrameId s.tbState.frames ∧ Shared u Anneal.Redb.LeafField.leaf c.a.args.accessor v := by
  let st := c.call s t
  have same : Stable s st := overlay _ _
  have arg : Params st [accessor,uint] [c.a.args.accessor,usize c.mid] [t,.none] :=
    .shared (live.keep same.toPreserve) (.plain rfl .nil)
  have callOk : evalStepTbWith c.a.prog tbProgramMeta 0 st = continuing
      (enterCalleeTb tbProgramMeta c.a.prog c.caller c.a.link.rest st 24 body_24
        [(accessor,c.a.args.accessor),(uint,usize c.mid)] [t,.none] (localPlace 14) (some 5)) := by
    unfold st Probe.call Probe.pc Probe.caller Frame.positionId
    cases c.a.fixed <;> rfl
  let ⟨u, ts, step, pres, top, ready⟩ := direct (s := st) (p := c.a.prog) (id := 24)
    (body := body_24) (indexed h fit) below arg rfl rfl rfl callOk
  cases ready with
  | plain bad _ => cases bad
  | @shared _ _ v _ _ _ first more =>
    cases more with
    | plain _ last =>
      cases last
      exact ⟨u, v, step, same.toPreserve.trans pres, top, first⟩

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

variable {s u z : StateTb} {v : Val} {t : TbTagVal} {xs : Bytes}

theorem Probe.pop (c : Probe) (keep : Preserve s z) (top : Top z s.nextFrameId s.tbState.frames)
    (argTag : TbTagVal) (page : Val) (pageTag : TbTagVal) (view : View z v t xs) :
    ∃ w tv, Steps c.a.prog ((c.body s argTag).done z v page t pageTag) (c.output w v tv) ∧
      Stable s w ∧ View w v tv xs := by
  let b := c.body s argTag
  let st := b.done z v page t pageTag
  have eq : Stable z st := overlay _ _
  let slots := b.slots (live v) (live page)
  have ret : evalStepTbWithState c.a.prog tbProgramMeta 0 st =
      retView st s.nextFrameId slots c.a.link c.a.positionId 5 14 c.a.positionBody.locals
        (c.ls unset unset) (c.ts .none) v t := by
    unfold st b Key.done Probe.body Probe.caller Frame.positionBody Frame.positionId
    cases c.a.fixed <;> rfl
  let ⟨u, exitOk, stable, pres⟩ := restore (eq.top top) (slots := slots)
    (fun _ => rfl) (keep.trans eq.toPreserve) rfl
  have validView := view.keep (eq.toPreserve.trans pres)
  let ⟨ok, disjoint, valid⟩ := validView.returnValid
  let ⟨w, tag, run, after, child⟩ := validView.live.share
  have write : writePlaceTb c.a.positionBody.locals (c.ls unset unset) (c.ts .none) w
      (localPlace 14) slice v tag =
      .ok (c.a.args.locals unset
        [word c.lo, word c.hi, dead, unit, unit, unset, dead, dead, word c.mid, dead, dead,
         live v, unset, unset, dead, dead, dead, unset, dead, unset, dead, dead, unset],
        c.a.args.tags .none tag, w) := by
    apply write_at view.check
    · unfold Frame.positionBody
      cases c.a.fixed <;> rfl
    all_goals rfl
  refine ⟨w, tag, Steps.one ?_, stable.trans after, validView.retag after.mem child⟩
  unfold evalStepTbWith
  change (match evalStepTbWithState c.a.prog tbProgramMeta 0 st with
    | .step u => StepResult.step u
    | .done (out, _) => .done out
    | .fault k => .fault k) = _
  rw [ret]
  unfold retView
  rw [exitOk]
  dsimp only
  rw [ok, disjoint, valid, run]
  dsimp only
  rw [write]
  rfl

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

def KeyBody (s : StateTb) (v : Val) (ks : List Bytes) : Prop :=
  ∀ {u : StateTb} (b : Key) {key : Bytes}, Preserve s u → b.ac = v →
    Receiver u b.ac b.t ks.length → b.i < ks.length → readAt ks b.i = some key →
      ∃ z x p t w, Steps b.prog (b.begin u) (b.done z x p t w) ∧
        Stable u z ∧ View z x t key

theorem key_read {s : StateTb} {a : Frame} {ks : List Bytes} {q : Bytes}
    (execute : KeyBody s a.args.accessor ks) : KeyRead s a ks q := by
  intro u b lo hi mid key prior _ _ ac _ input _ inside upper atKey
  let c : Probe := ⟨b,lo,hi,mid⟩
  have bound := Nat.lt_of_lt_of_le inside upper
  have fit := Nat.le_trans (Nat.le_of_lt bound) input.header.fit
  let ⟨z, t, start, keep, child⟩ :=
    Probe.prepare (c := c) (input.header.ref input.live) fit
  have now := input.keep keep
  let ⟨w, v, run, preserve, top, live⟩ := Probe.push (c := c) now.header child fit now.below
  let ⟨k, x, p, r, f, steps, after, view⟩ := execute (c.body z v)
    ((prior.trans keep.toPreserve).trans preserve) ac
    ⟨now.header.keep preserve, live, top.below⟩ bound atKey
  let ⟨out, tag, resume, done, result⟩ := Probe.pop c (preserve.trans after.toPreserve)
    (after.top top) v p f view
  exact ⟨out, x, tag, Steps.thenDo start (Steps.thenDo run (Steps.thenDo steps resume)),
    keep.trans done, result⟩

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

variable {s u : StateTb} {t : TbTagVal} {x : Val} {raw : Bytes}

def PageLimit (m : MemoryState) (v : Val) : Prop :=
  ∀ p n, v = .slicePtr p n → LimitedAt m p

theorem Table.operand (h : Table s x raw) (shared : Shared s Anneal.Redb.LeafField.leaf x t)
    {tys : List MirTy} {ls : List LocalSlot} {ts : List TbTagVal}
    (project : ∀ aid off, x = argument aid off →
      evalOperandToSlotTb tys ls ts s (.copy pagePlace) =
        readFieldTb s aid off 4 16 slice t ls ts) :
    ∃ z v w, evalOperandToSlotTb tys ls ts s (.copy pagePlace) =
        .ok (slice, some v, w, ls, ts, z) ∧ Stable s z ∧ View z v w raw ∧ PageLimit z.mem v := by
  let ⟨aid, off, p, n, arg, field, tag,limit⟩ := h
  rw [project aid off arg]
  subst x
  let ⟨z, step, pres⟩ := field.copy shared ls ts
  refine ⟨z, .slicePtr p n, pageTag s aid off, step, pres, tag.keep pres.toPreserve, ?_⟩
  intro q k eq
  cases eq
  rw [pres.mem]
  exact limit

theorem Table.copy (h : Table s x raw) (shared : Shared s Anneal.Redb.LeafField.leaf x t)
    {dst : Nat} {tys : List MirTy} {ls : List LocalSlot} {ts : List TbTagVal}
    (project : ∀ aid off, x = argument aid off →
      evalOperandToSlotTb tys ls ts s (.copy pagePlace) =
        readFieldTb s aid off 4 16 slice t ls ts) :
    ∃ z v w, evalRvalueTb {} (some dst) tys ls ts s slice (.use (.copy pagePlace)) [] =
        .ok (v, w, ls, ts, z) ∧ Stable s z ∧ View z v w raw ∧ PageLimit z.mem v := by
  let ⟨z, v, w, step, pres, view, limit⟩ := h.operand shared project
  refine ⟨z, v, w, ?_, pres, view, limit⟩
  have ok : refsValidInMemTb z.mem slice v (lookupLocalFacts dst [])
      (lookupPointeeSize dst []) [] [] = .ok () := view.ref.valid
  dsimp only [evalRvalueTb]
  rw [step]
  dsimp only
  rw [ok]
  rfl

abbrev Key.preLocals (b : Key) (x y : LocalSlot) :=
  [unset, live b.ac, word b.i, unset, unset, x, dead, dead, dead, dead, dead, dead, dead, dead, dead, y]

abbrev Key.preTags (b : Key) (t w : TbTagVal) :=
  [.none, b.t, .none, .none, .none, t] ++ List.replicate 9 .none ++ [w]

abbrev Key.early (b : Key) (s : StateTb) (idx : Nat) (x y : LocalSlot) (t w : TbTagVal) :=
  b.k.atPc s 24 0 idx (b.preLocals x y) (b.preTags t w)

structure Data where
  key : Key
  page : Val
  loan : TbTagVal
  original : TbTagVal

abbrev Data.locals (d : Data) (x y z : LocalSlot) (mid : List LocalSlot) :=
  [unset, live d.key.ac, word d.key.i, x, y, live d.page, z] ++ mid ++ [live d.page]

abbrev Data.tags (d : Data) (mid : List TbTagVal) :=
  [.none, d.key.t, .none, .none, .none, d.loan, .none] ++ mid ++ [d.original]

abbrev Data.start (d : Data) (s : StateTb) :=
  d.key.early s 5 (live d.page) (live d.page) d.loan d.original

variable {s : StateTb} {b : Key} {raw : Bytes}

theorem Key.page_copy (h : Table s b.ac raw) (shared : Shared s Anneal.Redb.LeafField.leaf b.ac b.t) :
    ∃ u x w, Steps b.prog (b.begin s) (b.early u 4 unset (live x) .none w) ∧
      Stable s u ∧ View u x w raw ∧ PageLimit u.mem x := by
  let st := b.early s 3 unset unset .none .none
  have init : Steps b.prog (b.begin s) st := Steps.move rfl (Steps.move rfl (Steps.one rfl))
  have pres : Stable s st := overlay _ _
  have project : ∀ aid off, b.ac = argument aid off →
      evalOperandToSlotTb body_24.locals (b.preLocals unset unset) (b.preTags .none .none)
        st (.copy pagePlace) =
      readFieldTb st aid off 4 16 slice b.t (b.preLocals unset unset) (b.preTags .none .none) := by
    intro aid off arg
    unfold Key.preLocals
    rw [arg]
    rfl
  let ⟨u, x, w, rhs, after, valid, limit⟩ :=
    (h.keep pres.toPreserve).copy (dst := 15) (shared.keep pres.toPreserve) project
  refine ⟨u, x, w, Steps.thenDo init (Steps.one ?_), pres.trans after, valid, limit⟩
  exact statement (body := body_24) rfl rfl rfl rfl (assign (s' := u) rfl rfl rhs
    (write_local valid.check rfl rfl rfl) rfl)

theorem Key.page_start (h : Table s b.ac raw) (shared : Shared s Anneal.Redb.LeafField.leaf b.ac b.t) :
    ∃ u x t w, Steps b.prog (b.begin s) (Data.start ⟨b,x,t,w⟩ u) ∧
      Stable s u ∧ View u x t raw ∧ PageLimit u.mem x := by
  let ⟨z, x, w, copy, before, view, limit⟩ := Key.page_copy (b := b) h shared
  have next : ∃ u t, Steps b.prog (b.early z 4 unset (live x) .none w)
      (b.early u 5 (live x) (live x) t w) ∧ Stable z u ∧ Ref u bytes x t :=
    borrow (ts' := fun t => b.preTags t w) view.ref rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u, t, step, after, ref⟩ := next
  exact ⟨u, x, t, w, Steps.thenDo copy step, before.trans after, view.retag after.mem ref.live,
    by rw [after.mem]; exact limit⟩

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.Retained Captured

abbrev side : Option Nat → Bool
  | none => false
  | some _ => true

abbrev Data.window (d : Data) (a : Option Nat) (dest x y : LocalSlot) :=
  match a with
  | none => d.locals unset unset unset [unset,dest,x,y,dead,dead,dead,dead]
  | some lo => d.locals unset unset unset [word lo,dead,dead,dead,unset,dest,x,y]

abbrev Data.windowTags (d : Data) (a : Option Nat) (result loan : TbTagVal) :=
  match a with
  | none => d.tags [.none,result,loan,.none,.none,.none,.none,.none]
  | some _ => d.tags [.none,.none,.none,.none,.none,result,loan,.none]

abbrev blockFor : Option Nat → Nat
  | none => 0
  | some _ => 2

abbrev pcFor : Option Nat → Nat
  | none => 9
  | some _ => 4

abbrev Data.ask (d : Data) (s : StateTb) (a : Option Nat) (i : Nat)
    (x y : LocalSlot) (t : TbTagVal) :=
  d.key.k.atPc s 24 (blockFor a) (pcFor a + i) (d.window a unset x y) (d.windowTags a .none t)

abbrev Data.asked (d : Data) (s : StateTb) (a : Option Nat) (t : TbTagVal) :=
  d.ask s a 3 (live d.key.ac) (word d.key.i) t

abbrev Data.suspended (d : Data) (a : Option Nat) :=
  d.key.k.frame 24 (blockFor a) (pcFor a + 3) (d.window a unset unset unset)
    (d.windowTags a .none .none)

abbrev indexSlot : Option Nat → Nat
  | none => 8
  | some _ => 12

abbrev Data.callee (d : Data) (s : StateTb) (a : Option Nat) (t : TbTagVal) : Key :=
  {d.key with k := nextLink s (d.suspended a) d.key.k.rest (indexSlot a) (blockFor a + 1), t := t}

abbrev Data.response (d : Data) (s : StateTb) (a : Option Nat) (n : Nat) :=
  d.key.k.atPc s 24 (blockFor a + 1) 0 (d.window a (live (someWord n)) unset unset)
    (d.windowTags a tagged .none)

variable {s : StateTb} {d : Data} {n : Nat} {a : Option Nat} {t : TbTagVal}

theorem Data.initial (d : Data) (s : StateTb) :
    Steps d.key.prog (d.start s) (d.ask s none 0 unset dead .none) :=
  Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.one rfl)))

theorem Data.prepare (a : Option Nat) (h : Receiver s d.key.ac d.key.t n) (bound : d.key.i < n) :
    ∃ u t, Steps d.key.prog (d.ask s a 0 unset dead .none) (d.asked u a t) ∧
      Stable s u ∧ Shared u Anneal.Redb.LeafField.leaf d.key.ac t := by
  have fit := Nat.le_trans (Nat.le_of_lt bound) h.header.fit
  have first : ∃ u t, Steps d.key.prog (d.ask s a 0 unset dead .none)
      (d.ask u a 1 (live d.key.ac) dead t) ∧ Stable s u ∧ Ref u Anneal.Redb.LeafField.leaf d.key.ac t := by
    cases a <;>
      exact borrow (ts' := d.windowTags _ .none) (h.header.ref h.shared)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u, x, start, pres, ref⟩ := first
  have last : Steps d.key.prog (d.ask u a 1 (live d.key.ac) dead x) (d.asked u a x) := by
    cases a <;> exact Steps.move rfl (Steps.one
      (assignAt rfl rfl rfl rfl rfl rfl rfl (small fit) rfl rfl rfl rfl))
  exact ⟨u, x, Steps.thenDo start last, pres, ref.live⟩

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.Retained Captured

variable {s z : StateTb} {d : Data} {n : Nat} {a : Option Nat} {t : TbTagVal}

theorem Data.push (a : Option Nat) (h : Receiver s d.key.ac d.key.t n)
    (live : Shared s Anneal.Redb.LeafField.leaf d.key.ac t) (bound : d.key.i < n) :
    ∃ u v, Steps d.key.prog (d.asked s a t)
        ((d.callee s a v).boundBegin u (side a)) ∧ Preserve s u ∧
      Top u s.nextFrameId s.tbState.frames ∧ Receiver u d.key.ac v n := by
  let st := d.asked s a t
  have same : Stable s st := overlay _ _
  have arg : Params st [accessor,uint] [d.key.ac,usize d.key.i] [t,.none] :=
    .shared (live.keep same.toPreserve) (.plain rfl .nil)
  have callOk : evalStepTbWith d.key.prog tbProgramMeta 0 st = continuing
      (enterCalleeTb tbProgramMeta d.key.prog (d.suspended a) d.key.k.rest st
        (boundId (side a)) (boundBody (side a)) [(accessor,d.key.ac),(uint,usize d.key.i)]
        [t,.none] (localPlace (indexSlot a)) (some (blockFor a + 1))) := by
    unfold st
    cases a <;> rfl
  have md : lookupBodyTbMeta (boundId (side a)) (boundBody (side a)).tbMeta
      tbProgramMeta.bodyMeta = {} := by cases a <;> rfl
  have formals : ((boundBody (side a)).locals.drop 1).take (boundBody (side a)).argumentCount =
      [accessor,uint] := by cases a <;> rfl
  have fit := Nat.le_trans (Nat.le_of_lt bound) h.header.fit
  let ⟨u, ts, step, pres, top, ready⟩ := direct (s := st) (p := d.key.prog)
    (body := boundBody (side a)) (indexed h.header fit) h.below arg rfl md formals callOk
  have keep := same.toPreserve.trans pres
  cases ready with
  | plain bad _ => cases bad
  | @shared _ _ v _ _ _ first more =>
    cases more with
    | plain _ last =>
      cases last
      exact ⟨u, v, step, keep, top, h.header.keep keep, first, top.below⟩

theorem Data.pop (d : Data) (a : Option Nat) (keep : Preserve s z)
    (top : Top z s.nextFrameId s.tbState.frames) (t : TbTagVal) {x : Nat} (fit : Fits x)
    (ls : List LocalSlot) (ts : List TbTagVal) (free : ∀ st, tbRetireSlots st ls = .ok st) :
    ∃ u, Steps d.key.prog ((d.callee s a t).boundDone z (side a) x ls ts)
      (d.response u a x) ∧ Stable s u := by
  let st := (d.callee s a t).boundDone z (side a) x ls ts
  have eq : Stable z st := overlay _ _
  let slots := live (someWord x) :: ls
  have ret : evalStepTbWithState d.key.prog tbProgramMeta 0 st =
      retDirect st s.nextFrameId slots d.key.k 24 (blockFor a + 1) (indexSlot a) body_24.locals
        (d.window a unset unset unset) (d.windowTags a .none .none) (.option uint)
        (someWord x) tagged := by
    unfold st
    cases a <;> rfl
  have plain : ∀ u, tbRetireSlots u slots = .ok u := fun u => free u
  exact Anneal.MirWp.Borrowed.pop (keep.trans eq.toPreserve) (eq.top top)
    (slots := slots) (tys := body_24.locals)
    (ls := d.window a unset unset unset) (ts := d.windowTags a .none .none)
    (dst := indexSlot a) (tag := tagged) plain fit.option
    (fun _ => by cases a <;> rfl) (old := none) (by cases a <;> rfl)
    (by cases a <;> rfl) (by cases a <;> rfl) ret

theorem Data.endpoint {prior : StateTb} {fmt : Layout} {raw : Bytes} {x : Nat}
    (calls : EndpointCalls prior d.key.ac fmt raw n) (pres : Preserve prior s)
    (h : Receiver s d.key.ac d.key.t n) (bound : d.key.i < n)
    (atPos : Search.endpoint (keyPositions fmt raw n) (side a) d.key.i = some x)
    (endOk : x ≤ raw.length) (fit : Fits x) :
    ∃ u, Steps d.key.prog (d.ask s a 0 unset dead .none) (d.response u a x) ∧ Stable s u := by
  let ⟨z, t, prepare, same, live⟩ := Data.prepare (d := d) a h bound
  let ⟨w, v, step, keep, top, receiver⟩ := Data.push (d := d) a (h.keep same) live bound
  let ⟨u, ls, ts, run, after, plain⟩ := calls (d.callee z a v) (side a)
    ((pres.trans same.toPreserve).trans keep) rfl receiver bound atPos endOk
  let ⟨out, last, final⟩ := d.pop a (keep.trans after.toPreserve) (after.top top) v fit ls ts plain
  exact ⟨out, Steps.thenDo prepare (Steps.thenDo step (Steps.thenDo run last)), same.trans final⟩

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.Retained Captured

abbrev Data.after (d : Data) (s : StateTb) (a : Option Nat) (x : Nat) :=
  let middle := match a with
    | none => [word x, unset, dead, dead, dead, dead, dead, dead]
    | some lo => [word lo, dead, dead, dead, word x, unset, dead, dead]
  d.key.k.atPc s 24 (blockFor a + 2) 0 (d.locals unset unset unset middle)
    (d.windowTags a .none .none)

abbrev Data.pair (d : Data) (s : StateTb) (x y : Nat) :=
  d.key.k.atPc s 24 4 1
    (d.locals unset unset unset [word x, dead, dead, dead, word y, dead, dead, dead])
    (d.windowTags none .none .none)

theorem unwrap (s : StateTb) (dst : Nat) {x : Nat} (h : Fits x) :
    execCoreCallTb {} dst {} s (.optionUnwrap uint) [(.option uint,someWord x)]
      [tagged] uint [] = (.ok (usize x) s.mem,.none,s) := by
  change tbUnwrapSome {} dst [] s uint (usize x) .none = _
  unfold tbUnwrapSome
  dsimp only
  rw [h.valid]
  rfl

theorem Data.unwrap (d : Data) (s : StateTb) (a : Option Nat) {x : Nat} (h : Fits x) :
    Steps d.key.prog (d.response s a x) (d.after s a x) := by
  let st := d.key.k.atPc s 24 (blockFor a + 1) 2
    (d.window a (live (someWord x)) dead dead) (d.windowTags a tagged .none)
  have before : Steps d.key.prog (d.response s a x) st := by
    unfold st
    cases a <;> exact Steps.move rfl (Steps.one rfl)
  apply Steps.thenDo before
  change Steps d.key.prog st (d.after st a x)
  unfold st
  cases a <;> exact Steps.one (eval_core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (Search.unwrap _ _ h) (write_at h.valid rfl rfl rfl rfl))

theorem Data.between (d : Data) (s : StateTb) (x : Nat) :
    Steps d.key.prog (d.after s none x) (d.ask s (some x) 0 unset dead .none) :=
  Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.one rfl)))

theorem Data.both {prior s : StateTb} {d : Data} {fmt : Layout} {raw : Bytes} {n x y : Nat}
    (calls : EndpointCalls prior d.key.ac fmt raw n) (pres : Preserve prior s)
    (h : Receiver s d.key.ac d.key.t n) (bound : d.key.i < n)
    (size : Fits raw.length)
    (first : keyPositions fmt raw n d.key.i = some x)
    (second : keyPositions fmt raw n (d.key.i+1) = some y)
    (le : x ≤ y) (limit : y ≤ raw.length) :
    ∃ u, Steps d.key.prog (d.start s) (d.pair u x y) ∧ Stable s u := by
  have lower := Nat.le_trans le limit
  have left : Fits x := Nat.lt_of_le_of_lt lower size
  have right : Fits y := Nat.lt_of_le_of_lt limit size
  let ⟨z, one, keep⟩ := Data.endpoint (d := d) (a := none) calls pres h bound
    first lower left
  let ⟨w, two, after⟩ := Data.endpoint (d := d) (a := some x) calls
    (pres.trans keep.toPreserve) (h.keep keep) bound second limit right
  refine ⟨w, ?_, keep.trans after⟩
  apply Steps.thenDo (d.initial s)
  apply Steps.thenDo one
  apply Steps.thenDo (d.unwrap z none left)
  apply Steps.thenDo (d.between z x)
  apply Steps.thenDo two
  apply Steps.thenDo (d.unwrap w (some x) right)
  exact Steps.one rfl

end Search
