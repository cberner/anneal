-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetPage

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

abbrev optionWord (n : Nat) := Val.optionVal (some (usize n))
abbrev someTag := TbTagVal.some .none

abbrev getterId (key last : Bool) : Nat :=
  if key then if last then Search.keyEndId else Search.keyStartId
  else if last then valueEndId else valueStartId

noncomputable abbrev getter (key last : Bool) : Body :=
  if key then if last then Search.keyEndBody else Search.keyStartBody else if last then valueEndBody else valueStartBody

abbrev returnBlock (key last : Bool) : Nat :=
  if key then if last then 26 else 6 else if last then 44 else 8

noncomputable abbrev getterIn (key last : Bool) (k : Link) (s : StateTb)
    (v : Val) (t : TbTagVal) (i : Nat) :=
  let body := getter key last
  k.atPc s (getterId key last) 0 0 (initLocalsLoop body [v,usize i] 0 body.locals)
    (tbInitCallLocalTags body.argumentCount [t,.none] 0 body.locals)

abbrev getterOut (key last : Bool) (k : Link) (s : StateTb) (x : Nat)
    (ls : List LocalSlot) (ts : List TbTagVal) :=
  k.atPc s (getterId key last) (returnBlock key last) (if last then 0 else 1)
    (live (optionWord x) :: ls) (someTag :: ts)

/-- Contract shared by the four position readers. The end reader accepts
an inclusive index, so its postcondition is the boundary one slot later. -/
def Reader [UnitEntry] (key last : Bool) (fmt : Layout) (raw : Bytes) (n : Nat)
    (pos : Nat → Option Nat) : Prop :=
  ∀ {s : StateTb} {v : Val} {t : TbTagVal} {i x : Nat} (k : Link),
    Page s v fmt raw n → Shared s accessorStruct v t → Below s.nextFrameId s.tbState.frames →
    i < n → pos (if last then i+1 else i) = some x → x ≤ raw.length →
    ∃ u ls ts, Steps selected (getterIn key last k s v t i) (getterOut key last k u x ls ts) ∧
      Stable s u ∧ ∀ st, tbRetireSlots st ls = .ok st

def Positions [UnitEntry] (key : Bool) (fmt : Layout) (raw : Bytes) (n : Nat)
    (pos : Nat → Option Nat) : Prop :=
  ∀ last, Reader key last fmt raw n pos

theorem indexArgs {m : MemoryState} {v : Val} {n i : Nat}
    (h : Header m v n) (fit : i < Retained.limit) :
    Valid m [(accessor,v),(unsigned,usize i)] [accessor,unsigned] [v,usize i] := by
  let ⟨aid, off, _, shape, _⟩ := h.count
  subst v
  refine ⟨rfl, rfl, ?_, Anneal.Redb.LeafHeader.accessor_refs h.nested [] rfl rfl ?_,
    h.call.owned, h.call.disjoint⟩
  · change (true && (checkValV2 (usize i) unsigned && true)) = true
    rw [valid fit]
    rfl
  · have ok : refsValidInMemTb m accessor (argument aid off) (lookupLocalFacts 1 [])
        (lookupPointeeSize 1 []) [] [] = .ok () := h.valid
    dsimp only [tbRefsValidList]
    rw [ok, h.nested]
    rfl

theorem getterCall [UnitEntry] {v : Val} {n i x : Nat} {st : StateTb}
    {fmt : Layout} {raw : Bytes} {pos : Nat → Option Nat}
    {key : Bool} (last : Bool) (contract : Reader key last fmt raw n pos)
    (page : Page st v fmt raw n) (below : Below st.nextFrameId st.tbState.frames)
    (bound : i < n) (fit : raw.length < Retained.limit)
    (measure : pos (if last then i+1 else i) = some x) (le : x ≤ raw.length)
    {tag : TbTagVal} (share : Shared st accessorStruct v tag)
    {outer : Link} {owner src ix dst target : Nat} {tys : List MirTy}
    {ls ls' : List LocalSlot} {ts ts' : List TbTagVal}
    (call : evalStepTbWith selected {} 0 st = continuing (enterCalleeTb {} selected
      (outer.frame owner src ix ls ts) outer.rest st (getterId key last) (getter key last)
      [(accessor,v),(unsigned,usize i)] [tag,.none] (localPlace dst) (some target)))
    (output : ∀ u, resolvePlaceDestTb tys ls ts u
      (localPlace dst) (.option machine) = .ok (imm dst, u))
    (prev : get ls dst = some unset)
    (wr : Borrowed.set ls dst (live (optionWord x)) = some ls')
    (tags : Borrowed.set ts dst someTag = some ts')
    (ret : ∀ z locals stored,
      let k := nextLink st (outer.frame owner src ix ls ts) outer.rest dst target
      let current := getterOut key last k z x locals stored
      evalStepTbWithState selected {} 0 current =
        retDirect current st.nextFrameId (live (optionWord x) :: locals) outer owner
          target dst tys ls ts (.option machine) (optionWord x) someTag) :
    ∃ u, Steps selected st (outer.atPc u owner target 0 ls' ts') ∧ Stable st u := by
  let k := nextLink st (outer.frame owner src ix ls ts) outer.rest dst target
  have args : Params st [accessor,unsigned] [v,usize i] [tag,.none] :=
    .shared share (.plain rfl .nil)
  have small : i < Retained.limit :=
    Nat.lt_trans bound (Nat.lt_of_le_of_lt page.header.fit (by decide))
  let ⟨u, _, push, pres, top, ready⟩ := direct (s := st) (p := selected) (id := getterId key last)
    (body := getter key last) (indexArgs page.header small) below args rfl
    (by cases key <;> cases last <;> rfl) (by cases key <;> cases last <;> rfl) call
  cases ready with
  | plain bad _ => cases bad
  | @shared _ _ tv _ _ _ inner more =>
    cases more with
    | plain _ more =>
      cases more
      let ⟨z, locals, stored, body, same, free⟩ := contract k (page.keep pres)
        inner top.below bound measure le
      let cur := getterOut key last k z x locals stored
      have eq : Stable z cur := overlay _ _
      have checked : checkValV2 (optionWord x) (.option machine) = true :=
        valid (Nat.lt_of_le_of_lt le fit)
      let ⟨out, done, keep⟩ := pop ((pres.trans same.toPreserve).trans eq.toPreserve)
        (eq.top (same.top top)) (slots := live (optionWord x) :: locals)
        (tys := tys) (ls := ls) (ts := ts) (dst := dst)
        (fun q => free q) checked output prev wr tags (ret z locals stored)
      exact ⟨out, push.thenDo (body.thenDo done), keep⟩

structure Readers [UnitEntry] (fmt : Layout) (raw : Bytes) (n : Nat) : Prop where
  keys : Positions true fmt raw n (Retained.keyPositions fmt raw n)
  values : ∀ base, Retained.keyPositions fmt raw n n = some base →
    Positions false fmt raw n (Retained.valuePositions fmt raw n base)

end Removals
