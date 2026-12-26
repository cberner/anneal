-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.SimpLemmas
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.MirWp.Reflection
public import Anneal.AutoV2.Lists
public import Anneal.AutoV2.Memory
public import Anneal.AutoV2.Region
public import Anneal.AutoV2.Leaves
public import Anneal.AutoV2.Pointee
public import Anneal.AutoV2.Values
public import Anneal.AutoV2.Cell
public import Anneal.AutoV2.Frame
public import Anneal.AutoV2.Load
public import Anneal.AutoV2.Shape
public import Anneal.AutoV2.Operand
public import Anneal.AutoV2.EnumRef
public import Anneal.AutoV2.Args

public section

/-!
# Borrows (`Anneal.AutoV2.Borrow`)

`absRef` describes `&place` and `&mut place` for a local, for `*k`, for a field
path below `*k`, and for the payload of an enum there. Borrowing a local moves
it into stack memory, as `promoteLocalToMemory` does.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

section
variable {W : WriteSet} {B : MemoryState} {tys : List MirTy} {st : List AS}
  {ls : List LocalSlot} {m : MemoryState}

/-- A described value has its declared type. -/
theorem AVOk.check : ∀ {a : AV} {ty : MirTy} {v : Val},
    AVOk W B tys ls ty a v → checkValV2 v ty = true
  | .any, _, _, h => ValOk.check h
  | .apart, _, _, h => ValOk.check h.1
  | .table _ _ _, _, _, h => ValOk.check h.1
  | .tag _ _, _, _, h => ValOk.check h.1
  | .range _ _, _, _, ⟨_, _, _, _, hc, _, _⟩ => hc
  | .bool _, _, _, ⟨ht, hv⟩ => by subst ht; subst hv; rfl
  | .test _ _ _ _ _, _, _, ⟨ht, _, _, _, hv, _⟩ => by subst ht; subst hv; rfl
  | .variant _, _, _, h => ValOk.check h.1
  | .discr _, _, _, ⟨ht, _, o, i, _, _, hi, hv⟩ => by
    subst ht
    subst hv
    refine variant_scalar_check ?_
    induction o with
    | none => injection hi with hi; exact .inl hi.symm
    | some x => injection hi with hi; exact .inr hi.symm
  | .discrAt _ _ _, _, _, ⟨ht, _, _, _, _, _, _, _, _, hi, hv⟩ => by
    subst ht
    subst hv
    exact discr_check hi
  | .own _, _, _, ⟨_, _, _, ht, hB, _, _, hv⟩ => by
    subst ht
    subst hv
    exact checkValV2_cellRef (isBorrowable_inv hB).1
  | .ownSlice _ _, _, _, ⟨_, _, _, ht, _, _, _, hv⟩ => by
    subst ht
    subst hv
    rfl
  | .rel (.len _), _, _, ⟨_, _, _, hc, _⟩ => hc
  | .rel (.idx _), _, _, ⟨_, _, _, _, hc, _⟩ => hc
  | .rel (.below _ _), _, _, ⟨_, _, _, ht, hv, _⟩ => by
    subst ht
    subst hv
    rfl
  | .rel (.raw _), _, _, ⟨_, _, _, _, _, _, _, hc, _⟩ => hc
  | .pair _ _, _, _, ⟨t1, t2, v1, v2, ht, hv, h1, h2⟩ => by
    subst ht
    subst hv
    change (checkValV2 v1 t1 && (checkValV2 v2 t2 && true)) = true
    rw [h1.check, h2.check]
    rfl

theorem FrameOk.cell_alloc (h : FrameOk W B tys st ls m) {j : LocalId}
    {aid : AllocId} {o : Nat}
    (hj : Trusted.MirSemantics.getElem? ls j = some (.indirect ⟨aid, o⟩)) :
    ∃ al, look m aid = some al := by
  have hlt := lt_of_getElem? hj
  rw [h.len] at hlt
  exact match getElem?_of_lt hlt with
  | ⟨ty, hty⟩ => by
    exact match h.slots j ty hty with
    | ⟨s, sl, _, hl, hOk⟩ => by
      rw [hj] at hl
      injection hl with hl
      subst hl
      induction s with
      | dead => cases hOk
      | raw => exact match hOk with | ⟨_, h1⟩ => nomatch h1
      | junk => exact absurd rfl (hOk _)
      | part _ _ => exact match hOk with | ⟨_, _, _, _, _, h2, _⟩ => nomatch h2
      | val a =>
        exact match hOk with
        | ⟨_, hv, _⟩ => by injection hv
      | cell a =>
        exact match hOk with
        | ⟨_, _, al, _, _, hsl, hal, _⟩ => by
          injection hsl with hsl
          injection hsl with hsl _
          subst hsl
          exact ⟨al, hal⟩
      | either a =>
        exact match hOk with
        | ⟨_, .inl ⟨_, hv, _⟩⟩ => by injection hv
        | ⟨_, .inr ⟨_, al, _, _, hsl, hal, _⟩⟩ => by
          injection hsl with hsl
          injection hsl with hsl _
          subst hsl
          exact ⟨al, hal⟩

/-- The next allocation is unknown to the snapshot and to every local. -/
theorem FrameOk.next_fresh (h : FrameOk W B tys st ls m) :
    look B m.nextAllocId = none ∧
      ∀ j o, Trusted.MirSemantics.getElem? ls j ≠
        some (.indirect ⟨m.nextAllocId, o⟩) := by
  constructor
  · induction hB : look B m.nextAllocId with
    | none => rfl
    | some a =>
      exact match h.ext.keep _ a hB with
      | ⟨b, hb, _⟩ => by exact absurd (h.wf _ b hb).1 (Nat.lt_irrefl _)
  · intro j o hj
    exact match h.cell_alloc hj with
    | ⟨al, hal⟩ => by exact absurd (h.wf _ al hal).1 (Nat.lt_irrefl _)

theorem splice_all {xs bs : List AllocByte} (h : xs.length = bs.length) :
    xs.take 0 ++ bs ++ xs.drop (0 + bs.length) = bs := by
  rw [Nat.zero_add, ← h, drop_length, List.append_nil]
  rfl

/-- Allocating stack memory and storing a value into it. -/
theorem store_fresh (hWf : MemWf m) {ty : MirTy} {lay : LayoutData}
    {bs : List AllocByte} {v : Val} (hLay : layoutOfTyV2 ty = some lay)
    (hEnc : encodeValV2 profileV2TargetEndian ty v = .ok bs)
    (hLen : bs.length = lay.size) (hSz : lay.size < isizeMaxBytes) :
    ∃ m' al, storeIndirectV2 (allocateStack m lay).1 ty
        ⟨m.nextAllocId, 0⟩ v = .ok m' ∧
      MemUpd m m.nextAllocId al m' ∧ al.live = true ∧
      al.mutability = .mut ∧ al.alignLog2 = lay.alignLog2 ∧
      al.bytes = bs := by
  have hu := allocateStack_upd hWf lay
  have hRep : (List.replicate lay.size AllocByte.uninit).length = lay.size :=
    List.length_replicate
  have hWf1 : MemWf (allocateStack m lay).1 := by
    refine hWf.upd hu ?_
    change (List.replicate lay.size AllocByte.uninit).length < _
    rw [hRep]
    exact hSz
  have hIn : 0 + bs.length ≤ (freshStack m lay).bytes.length := by
    rw [Nat.zero_add, hLen]
    exact Nat.le_of_eq hRep.symm
  exact match writeBytes_ok hWf1 hu.same rfl rfl (isAligned_zero rfl) hIn with
  | ⟨m', hW, hor⟩ => by
    have hStore : storeIndirectV2 (allocateStack m lay).1 ty
        ⟨m.nextAllocId, 0⟩ v = .ok m' := by
      unfold storeIndirectV2
      rw [hLay]
      dsimp only
      rw [hEnc]
      exact hW
    induction hor with
    | inl hz =>
      exact match hz with
      | ⟨hz0, he⟩ => by
        subst he
        refine ⟨_, freshStack m lay, hStore, hu, rfl, rfl, rfl, ?_⟩
        change List.replicate lay.size AllocByte.uninit = bs
        rw [← hLen, hz0]
        cases bs with
        | nil => rfl
        | cons b bs => injection hz0
    | inr hu2 =>
      refine ⟨m', splice (freshStack m lay) 0 bs, hStore, ?_, rfl, rfl, rfl,
        ?_⟩
      · exact ⟨Nat.le_trans hu.next hu2.next, hu2.lt, hu2.same,
          fun i hi => (hu2.other i hi).trans (hu.other i hi),
          Nat.le_trans hu.size hu2.size⟩
      · exact splice_all (hRep.trans hLen.symm)

/-- Borrowing a local that holds a value moves it into memory. -/
theorem promote_ok (h : FrameOk W B tys st ls m) {k : LocalId} {ty : MirTy}
    {a : AV} {sl : LocalSlot}
    (hty : Trusted.MirSemantics.getElem? tys k = some ty)
    (hl : Trusted.MirSemantics.getElem? ls k = some sl)
    (hOk : SlotOk W B tys ls m ty (.val a) sl)
    (hs : a.isSimple = true) (hB : isBorrowable ty = true) :
    ∃ ls' m' aid,
      promoteLocalToMemory tys ls m k = .ok (ty, ⟨aid, 0⟩, ls', m') ∧
      Trusted.MirSemantics.getElem? ls' k = some (.indirect ⟨aid, 0⟩) ∧
      FrameOk W B tys (setSlot k (.cell a) st) ls' m' := by
  exact match hOk, isBorrowable_inv hB with
  | ⟨v, hv, hAV⟩, ⟨hCell, _, _, lay, hLay, hSz⟩ => by
    subst hv
    have hFresh := h.next_fresh
    exact match cell_codec hCell hAV.check with
    | ⟨lay', bs, hLay', hEnc, hLen, hDec⟩ => by
      rw [hLay] at hLay'
      injection hLay' with hLay'
      subst hLay'
      exact match store_fresh h.wf hLay hEnc hLen hSz with
      | ⟨m', al, hStore, hu, hl1, hl2, hl3, hl4⟩ => by
        exact match setElem?_spec (LocalSlot.indirect ⟨m.nextAllocId, 0⟩)
              hl with
        | ⟨ls', hSet, hSame, _, _⟩ => by
          refine ⟨ls', m', m.nextAllocId, ?_, hSame, ?_⟩
          · unfold promoteLocalToMemory
            rw [hty, hl]
            dsimp only
            rw [hLay]
            dsimp only
            change (match storeIndirectV2 (allocateStack m lay).1 ty
                ⟨m.nextAllocId, 0⟩ v with
              | .error k => Except.error k
              | .ok mem2 =>
                match setElem? ls k (.indirect ⟨m.nextAllocId, 0⟩) with
                | some locals1 =>
                  Except.ok (ty, (⟨m.nextAllocId, 0⟩ : MemPlace), locals1,
                    mem2)
                | none => Except.error FaultKind.unsupported) = _
            rw [hStore]
            dsimp only
            rw [hSet]
          · have hOwn : OwnUpd B ls k m m' :=
              Or.inr ⟨m.nextAllocId, al, hu, (by rw [hl4, hLen]; exact hSz),
                hFresh.1, fun j o _ => hFresh.2 j o⟩
            refine h.step hty hSet hOwn (fun aid o he => ?_)
              ⟨hs, _, al, lay, v, rfl, hu.same, hl1, hl2, hLay, hl3, ?_, ?_,
                hAV.simple hs⟩
            · injection he with he
              injection he with he _
              subst he
              exact ⟨hFresh.1, fun j o' _ => hFresh.2 j o'⟩
            · rw [hl4, hLen]
            · rw [hl4]
              exact hDec

/-- Borrowing a local that already lives in memory changes nothing. -/
theorem promote_cell {k : LocalId} {ty : MirTy} {a : AV} {sl : LocalSlot}
    (hty : Trusted.MirSemantics.getElem? tys k = some ty)
    (hl : Trusted.MirSemantics.getElem? ls k = some sl)
    (hOk : SlotOk W B tys ls m ty (.cell a) sl)
    (hB : isBorrowable ty = true) :
    ∃ aid, promoteLocalToMemory tys ls m k = .ok (ty, ⟨aid, 0⟩, ls, m) ∧
      Trusted.MirSemantics.getElem? ls k = some (.indirect ⟨aid, 0⟩) := by
  exact match hOk with
  | ⟨_, aid, al, lay, v, hsl, _⟩ => by
    subst hsl
    refine ⟨aid, ?_, hl⟩
    unfold promoteLocalToMemory
    rw [hty, hl]
    dsimp only
    rw [isUnsized_of_cell (isBorrowable_inv hB).1]
    rfl

/-- A reference to a local passes the reference check. -/
theorem own_refValid (h : FrameOk W B tys st ls m) {k : LocalId} {ty : MirTy}
    {a : AV} {aid : AllocId} (rm : Mutability)
    (hty : Trusted.MirSemantics.getElem? tys k = some ty)
    (hst : Trusted.MirSemantics.getElem? st k = some (.cell a))
    (hB : isBorrowable ty = true)
    (hl : Trusted.MirSemantics.getElem? ls k = some (.indirect ⟨aid, 0⟩)) :
    refValidInMem m rm ty (.ptr ⟨some aid, 0, .isize⟩) = .ok () := by
  exact match h.slot hty hst with
  | ⟨sl, hl', _, aid', al, lay, v, hsl, hal, h1, h2, h3, h4, h5, h6, h7⟩ => by
    subst hsl
    rw [hl] at hl'
    injection hl' with hl'
    injection hl' with hl'
    injection hl' with hl' _
    subst hl'
    exact refValid_cell hB h3 hal h1 h2 h4 h5 h6 h7.check

end

/-! ## `&place` -/

/-- Description of a borrow with type `dstTy`, and the frame after it. -/
@[expose] noncomputable def absRef (tys : List MirTy) (st : List AS)
    (dstTy : MirTy) (rm : Mutability) (place : Place) :
    Option (AV × List AS) :=
  match Trusted.MirSemantics.getElem? tys place.localId,
      Trusted.MirSemantics.getElem? st place.localId with
  | some ty, some s =>
    match place.projection with
    | [] =>
      if isBorrowable ty && MirTy.beq dstTy (.ref rm ty) then
        match s with
        | .val a =>
          if a.isSimple then
            some (.own place.localId, setSlot place.localId (.cell a) st)
          else none
        | .cell _ => some (.own place.localId, st)
        | .either a =>
          some (.own place.localId, setSlot place.localId (.cell a) st)
        | _ => none
      else none
    | [.deref] =>
      match asRef ty with
      | none => none
      | some (sm, pt) =>
        if !(Mutability.beq sm .shared && Mutability.beq rm .mut) &&
            MirTy.beq dstTy (.ref rm pt) && !tyHasDynV2 pt then
          match s with
          | .val .any => some (.any, st)
          | .val .apart => some (.apart, st)
          | .val (.table lo hi n) => some (.table lo hi n, st)
          | .val (.own j) =>
            match Trusted.MirSemantics.getElem? st j with
            | some (.cell _) => some (.own j, st)
            | _ => none
          | _ => none
        else none
    | .deref :: p :: ps =>
      match asRef ty with
      | none => none
      | some (sm, pt) =>
        match s with
        | .val .any =>
          if allFields (p :: ps) &&
              !(Mutability.beq sm .shared && Mutability.beq rm .mut) &&
              !pathIsUnderAlignedV2 ty (.deref :: p :: ps) &&
              !(Mutability.beq rm .mut &&
                projsDowncastMutUnsafeV2 ty (.deref :: p :: ps)) then
            match projectMemoryLayoutV2 pt (p :: ps) with
            | .ok (leafTy, d) =>
              if isPart pt d leafTy && MirTy.beq dstTy (.ref rm leafTy) then
                some (.any, st)
              else none
            | .error _ => none
          else none
        | .val (.tag j i) =>
          if Mutability.beq rm .shared &&
              isPayloadRef dstTy ty pt (p :: ps) j i then
            some (.any, st)
          else none
        | _ => none
    | _ => none
  | _, _ => none

section
variable {W : WriteSet} {B : MemoryState} {tys : List MirTy} {st : List AS}
  {ls : List LocalSlot} {m : MemoryState}

/-- What a sound transfer of an rvalue provides. -/
@[expose] def RvalOk (W : WriteSet) (B : MemoryState) (tys : List MirTy)
    (vt : List VTableDesc) (ls : List LocalSlot) (m : MemoryState)
    (dstTy : MirTy) (rv : Rvalue) (a : AV) (st' : List AS) : Prop :=
  ∃ v ls' m', evalRvalueV2 tys ls m dstTy rv vt = .ok (v, ls', m') ∧
    FrameOk W B tys st' ls' m' ∧ AVOk W B tys ls' dstTy a v

theorem absRef_local_ok (h : FrameOk W B tys st ls m) {vt : List VTableDesc}
    {k : LocalId} {ty dstTy : MirTy} {rm : Mutability} {s : AS} {a : AV}
    {st' : List AS} (hty : Trusted.MirSemantics.getElem? tys k = some ty)
    (hst : Trusted.MirSemantics.getElem? st k = some s)
    (ha : absRef tys st dstTy rm ⟨k, []⟩ = some (a, st')) :
    RvalOk W B tys vt ls m dstTy (.ref rm ⟨k, []⟩) a st' := by
  unfold absRef at ha
  dsimp only at ha
  rw [hty, hst] at ha
  dsimp only at ha
  induction hc : (isBorrowable ty && MirTy.beq dstTy (.ref rm ty)) with
  | false => rw [hc] at ha; injection ha
  | true =>
    rw [hc] at ha
    have hB := bool_and_left hc
    have hEqT := bool_and_right hc
    have hD : dstTy = .ref rm ty := mirTy_beq_sound _ _ hEqT
    have hFin : ∀ {st1 : List AS} {ls1 : List LocalSlot} {m1 : MemoryState}
        {aid : AllocId} {b : AV}, FrameOk W B tys st1 ls1 m1 →
        Trusted.MirSemantics.getElem? st1 k = some (.cell b) →
        Trusted.MirSemantics.getElem? ls1 k = some (.indirect ⟨aid, 0⟩) →
        promoteLocalToMemory tys ls m k = .ok (ty, ⟨aid, 0⟩, ls1, m1) →
        RvalOk W B tys vt ls m dstTy (.ref rm ⟨k, []⟩) (.own k) st1 := by
      intro st1 ls1 m1 aid b h1 hst1 hl1 hP
      refine ⟨.ptr ⟨some aid, 0, .isize⟩, ls1, m1, ?_, h1,
        ⟨rm, ty, aid, hD, hB, hty, hl1, rfl⟩⟩
      change evalRefRvalueV2 tys ls m dstTy rm ⟨k, []⟩ vt = _
      unfold evalRefRvalueV2
      dsimp only
      rw [hP]
      dsimp only
      rw [hEqT]
      change (match refValidInMem m1 rm ty (.ptr ⟨some aid, 0, .isize⟩) with
        | .error k => Except.error k
        | .ok () => Except.ok (Val.ptr ⟨some aid, 0, .isize⟩, ls1, m1)) = _
      rw [own_refValid h1 rm hty hst1 hB hl1]
    induction s with
    | val b =>
      dsimp only at ha
      induction hs : b.isSimple with
      | false => rw [hs] at ha; injection ha
      | true =>
        rw [hs] at ha
        injection ha with ha
        injection ha with h1 h2
        subst h1
        subst h2
        exact match h.slot hty hst with
        | ⟨sl, hl, hOk⟩ => by
          exact match promote_ok h hty hl hOk hs hB with
          | ⟨ls1, m1, aid, hP, hl1, hF⟩ => by
            exact hFin hF (getElem?_setSlot_same hst) hl1 hP
    | cell b =>
      injection ha with ha
      injection ha with h1 h2
      subst h1
      subst h2
      exact match h.slot hty hst with
      | ⟨sl, hl, hOk⟩ => by
        exact match promote_cell hty hl hOk hB with
        | ⟨aid, hP, hl1⟩ => by exact hFin h hst hl1 hP
    | either b =>
      injection ha with ha
      injection ha with h1 h2
      subst h1
      subst h2
      exact match h.slot hty hst with
      | ⟨sl, hl, hOk⟩ => by
        induction hOk.split with
        | inl hVal =>
          exact match promote_ok h hty hl hVal hOk.1 hB with
          | ⟨ls1, m1, aid, hP, hl1, hF⟩ => by
            exact hFin hF (getElem?_setSlot_same hst) hl1 hP
        | inr hCell =>
          exact match promote_cell hty hl hCell hB with
          | ⟨aid, hP, hl1⟩ => by
            rw [hl] at hl1
            injection hl1 with hl1
            subst hl1
            have hF : FrameOk W B tys (setSlot k (.cell b) st) ls m :=
              h.step hty (setElem?_self hl) (.inl rfl) (fun aid' o he => by
                injection he with he
                injection he with he _
                subst he
                exact ⟨h.fresh k aid 0 hl, fun j o' hne hc =>
                  hne (h.apart j k aid o' 0 hc hl)⟩) hCell
            exact hFin hF (getElem?_setSlot_same hst) hl hP
    | _ => injection ha

/-- A thin reference that points to a valid pointee is a valid value. -/
theorem ValOk.thin {m : MemoryState} {mu : Mutability} {ty : MirTy}
    {aid : AllocId} {o : UInt64}
    (h : PointsTo m W (Mutability.beq mu .mut) ty aid o.toNat) :
    ValOk m W (.ref mu ty) (.ptr ⟨some aid, o, .isize⟩) :=
  .ref ⟨rfl, aid, rfl, h⟩

/-- Whether a reference of mutability `sm` may be reborrowed as `rm`. -/
theorem ValOk.reborrow {m : MemoryState} {sm rm : Mutability} {ty : MirTy}
    {v : Val} (hg : (!(Mutability.beq sm .shared &&
      Mutability.beq rm .mut)) = true)
    (h : ValOk m W (.ref sm ty) v) : ValOk m W (.ref rm ty) v := by
  induction h.ref_inv with
  | inl hS =>
    exact match hS with
    | ⟨w, s, p, len, ht, hv, hSl⟩ => by
      subst ht
      subst hv
      induction sm with
      | shared =>
        induction rm with
        | shared => exact .ref ⟨w, s, rfl, hSl⟩
        | «mut» => injection hg
      | «mut» =>
        induction rm with
        | shared => exact .ref ⟨w, s, rfl, hSl.shared⟩
        | «mut» => exact .ref ⟨w, s, rfl, hSl⟩
  | inr hP =>
    exact match hP with
    | ⟨p, aid, hv, hw, hp, hPt⟩ => by
      subst hv
      induction p with
      | mk pa o pw =>
        dsimp only at hw hp hPt
        subst hw
        subst hp
        induction sm with
        | shared =>
          induction rm with
          | shared => exact ValOk.thin hPt
          | «mut» => injection hg
        | «mut» =>
          induction rm with
          | shared => exact ValOk.thin hPt.shared
          | «mut» => exact ValOk.thin hPt

theorem refValid_vtables {vt : List VTableDesc} {m : MemoryState}
    {rm : Mutability} {ty : MirTy} {v : Val} (h : tyHasDynV2 ty = false) :
    refValidInMemWithVTables vt m rm ty v = refValidInMem m rm ty v := by
  cases ty with
  | dynTrait t => injection h
  | _ => rfl

theorem absRef_deref_ok (h : FrameOk W B tys st ls m) {vt : List VTableDesc}
    {k : LocalId} {ty dstTy : MirTy} {rm : Mutability} {s : AS} {a : AV}
    {st' : List AS} (hty : Trusted.MirSemantics.getElem? tys k = some ty)
    (hst : Trusted.MirSemantics.getElem? st k = some s)
    (ha : absRef tys st dstTy rm ⟨k, [.deref]⟩ = some (a, st')) :
    RvalOk W B tys vt ls m dstTy (.ref rm ⟨k, [.deref]⟩) a st' := by
  unfold absRef at ha
  dsimp only at ha
  rw [hty, hst] at ha
  dsimp only at ha
  induction h1 : asRef ty with
  | none => rw [h1] at ha; injection ha
  | some r =>
    exact match r, h1 with
    | (sm, pt), h1 => by
      rw [h1] at ha
      have h2 := asRef_eq h1
      subst h2
      dsimp only at ha
      induction h3 : (!(Mutability.beq sm .shared && Mutability.beq rm .mut) &&
          MirTy.beq dstTy (.ref rm pt) && !tyHasDynV2 pt) with
      | false => rw [h3] at ha; injection ha
      | true =>
        rw [h3] at ha
        have h4 := bool_and_left h3
        have hG := bool_and_left h4
        have hEqT := bool_and_right h4
        have hD : dstTy = .ref rm pt := mirTy_beq_sound _ _ hEqT
        have hDyn := bool_not_true_eq_false (bool_and_right h3)
        have hG' : (Mutability.beq sm .shared && Mutability.beq rm .mut) =
            false := bool_not_true_eq_false hG
        have hEval : ∀ v : Val,
            Trusted.MirSemantics.getElem? ls k =
              some (.immediate (some v)) →
            refValidInMem m rm pt v = .ok () →
            evalRvalueV2 tys ls m dstTy (.ref rm ⟨k, [.deref]⟩) vt =
              .ok (v, ls, m) := by
          intro v hl hR
          rw [hD]
          change evalRefRvalueV2 tys ls m (.ref rm pt) rm ⟨k, [.deref]⟩ vt = _
          unfold evalRefRvalueV2
          dsimp only
          rw [hty, hl]
          dsimp only
          rw [hG', mirTy_beq_refl]
          change (match refValidInMemWithVTables vt m rm pt v with
            | .error k => Except.error k
            | .ok () => Except.ok (v, ls, m)) = _
          rw [refValid_vtables hDyn, hR]
        induction s with
        | val b =>
          exact match h.slot hty hst with
          | ⟨sl, hl, v, hv, hAV⟩ => by
            subst hv
            induction b with
            | any =>
              injection ha with ha
              injection ha with h5 h6
              subst h5
              subst h6
              have hV : ValOk B W (.ref rm pt) v :=
                ValOk.reborrow hG (show ValOk B W (.ref sm pt) v from hAV)
              refine ⟨v, ls, m, hEval v hl (hV.ext h.ext).ref_refValid, h, ?_⟩
              rw [hD]
              exact hV
            | apart =>
              injection ha with ha
              injection ha with h5 h6
              subst h5
              subst h6
              have hV : ValOk B W (.ref rm pt) v :=
                ValOk.reborrow hG (show ValOk B W (.ref sm pt) v from hAV.1)
              refine ⟨v, ls, m, hEval v hl (hV.ext h.ext).ref_refValid, h, ?_⟩
              rw [hD]
              refine ⟨hV, ?_⟩
              have hA : Apart W (.ref sm pt) v := hAV.2
              cases hA with
              | slice hA =>
                induction rm with
                | shared => exact .slice hA
                | «mut» => injection hG
            | table lo hi n =>
              injection ha with ha
              injection ha with h5 h6
              subst h5
              subst h6
              have hV : ValOk B W (.ref rm pt) v :=
                ValOk.reborrow hG (show ValOk B W (.ref sm pt) v from hAV.1)
              refine ⟨v, ls, m, hEval v hl (hV.ext h.ext).ref_refValid, h, ?_⟩
              rw [hD]
              refine ⟨hV, ?_⟩
              have hT : Table W B lo hi (.ref sm pt) v n := hAV.2
              have hR : rm = .shared := by
                induction rm with
                | shared => rfl
                | «mut» => cases hT <;> injection hG
              subst hR
              cases hT with
              | one hT => exact .one hT
              | array hT => exact .array hT
              | slice hT => exact .slice hT
            | own j =>
              dsimp only at ha
              induction hsj : Trusted.MirSemantics.getElem? st j with
              | none => rw [hsj] at ha; injection ha
              | some sj =>
                rw [hsj] at ha
                induction sj with
                | cell b =>
                  injection ha with ha
                  injection ha with h5 h6
                  subst h5
                  subst h6
                  exact match hAV with
                  | ⟨mu', pt', aid, hRef, hB, htj, hlj, hv⟩ => by
                    injection hRef with _ hp'
                    subst hp'
                    subst hv
                    refine ⟨_, ls, m, hEval _ hl
                      (own_refValid h rm htj hsj hB hlj), h, ?_⟩
                    exact ⟨rm, pt, aid, hD, hB, htj, hlj, rfl⟩
                | _ => injection ha
            | _ => injection ha
        | _ => injection ha

theorem toNat_ofNat_lt {n : Nat} (h : n < Nat.pow 2 64) :
    (UInt64.ofNat n).toNat = n := toNat_uint64_ofNat_lt h

theorem resolve_deref_fields (ps : List ProjectionElem)
    (h : allFields ps = true) :
    resolveIndexProjsV2 tys ls m (.deref :: ps) = .ok (.deref :: ps) := by
  unfold resolveIndexProjsV2
  rw [resolve_allFields ps h]
  rfl

/-- Borrowing a part of the pointee of a valid reference. -/
theorem placeAddr_part {mu : Mutability} {pt leafTy : MirTy} {k : LocalId}
    {aid : AllocId} {o : UInt64} {d : Nat} {rest : List ProjectionElem}
    (hty : Trusted.MirSemantics.getElem? tys k = some (.ref mu pt))
    (hl : Trusted.MirSemantics.getElem? ls k =
      some (.immediate (some (.ptr ⟨some aid, o, .isize⟩))))
    (hP : PointsTo m W (Mutability.beq mu .mut) pt aid o.toNat)
    (hLayout : projectMemoryLayoutV2 pt rest = .ok (leafTy, d)) :
    placeAddrV2 tys ls m true k (.deref :: rest) =
      .ok (leafTy, mu, ⟨some aid, UInt64.ofNat (o.toNat + d), .isize⟩, ls,
        m) := by
  exact match hP.supported, hP.alloc with
  | ⟨_, _, hp⟩, ⟨a, lay, hLay, _, ha, hLive, _, hal, hb⟩ => by
    have hf : findAllocation aid m.allocations = some a := ha
    have hIB : isInBounds a o.toNat lay.size = true := nat_ble_true hb
    unfold placeAddrV2
    rw [hty, hl]
    dsimp only
    rw [isUnsized_of_leaves hp, hLay, hLayout]
    dsimp only
    rw [hf]
    dsimp only
    rw [hLive, hIB, hal]
    rfl

/-- `evalRefRvalueV2` on a field path below a valid reference. -/
theorem evalRef_fields {vt : List VTableDesc} {sm rm : Mutability}
    {pt leafTy dstTy : MirTy} {k : LocalId} {aid : AllocId} {o : UInt64}
    {d : Nat} {p : ProjectionElem} {ps : List ProjectionElem}
    (hty : Trusted.MirSemantics.getElem? tys k = some (.ref sm pt))
    (hl : Trusted.MirSemantics.getElem? ls k =
      some (.immediate (some (.ptr ⟨some aid, o, .isize⟩))))
    (hF : allFields (p :: ps) = true)
    (hUA : pathIsUnderAlignedV2 (.ref sm pt) (.deref :: p :: ps) = false)
    (hDc : (Mutability.beq rm .mut &&
      projsDowncastMutUnsafeV2 (.ref sm pt) (.deref :: p :: ps)) = false)
    (hG : (!(Mutability.beq sm .shared && Mutability.beq rm .mut)) = true)
    (hP : PointsTo m W (Mutability.beq sm .mut) pt aid o.toNat)
    (hLayout : projectMemoryLayoutV2 pt (p :: ps) = .ok (leafTy, d))
    (hEqT : MirTy.beq dstTy (.ref rm leafTy) = true)
    (hR : refValidInMem m rm leafTy
      (.ptr ⟨some aid, UInt64.ofNat (o.toNat + d), .isize⟩) = .ok ()) :
    evalRvalueV2 tys ls m dstTy (.ref rm ⟨k, .deref :: p :: ps⟩) vt =
      .ok (.ptr ⟨some aid, UInt64.ofNat (o.toNat + d), .isize⟩, ls, m) := by
  induction p with
  | field i t =>
    exact evalRef_place hty (resolve_deref_fields (.field i t :: ps) hF)
      (fun _ _ _ h => nomatch h) hUA hDc (placeAddr_part hty hl hP hLayout)
      (bool_not_true_eq_false hG) hEqT hR
  | _ => injection hF

theorem absRef_fields_ok (h : FrameOk W B tys st ls m) {vt : List VTableDesc}
    {k : LocalId} {ty dstTy : MirTy} {rm : Mutability} {s : AS} {a : AV}
    {st' : List AS} {p : ProjectionElem} {ps : List ProjectionElem}
    (hty : Trusted.MirSemantics.getElem? tys k = some ty)
    (hst : Trusted.MirSemantics.getElem? st k = some s)
    (ha : absRef tys st dstTy rm ⟨k, .deref :: p :: ps⟩ = some (a, st')) :
    RvalOk W B tys vt ls m dstTy (.ref rm ⟨k, .deref :: p :: ps⟩) a st' := by
  unfold absRef at ha
  dsimp only at ha
  rw [hty, hst] at ha
  dsimp only at ha
  induction h1 : asRef ty with
  | none => rw [h1] at ha; injection ha
  | some r =>
    exact match r, h1 with
    | (sm, pt), h1 => by
      rw [h1] at ha
      have h2 := asRef_eq h1
      subst h2
      dsimp only at ha
      induction s with
      | val b =>
        induction b with
        | any =>
          dsimp only at ha
          induction h3 : (allFields (p :: ps) &&
              !(Mutability.beq sm .shared && Mutability.beq rm .mut) &&
              !pathIsUnderAlignedV2 (.ref sm pt) (.deref :: p :: ps) &&
              !(Mutability.beq rm .mut &&
                projsDowncastMutUnsafeV2 (.ref sm pt)
                  (.deref :: p :: ps))) with
          | false => rw [h3] at ha; injection ha
          | true =>
            rw [h3] at ha
            have h4 := bool_and_left h3
            have h5 := bool_and_left h4
            have hF := bool_and_left h5
            have hG := bool_and_right h5
            have hUA := bool_not_true_eq_false (bool_and_right h4)
            have hDc := bool_not_true_eq_false (bool_and_right h3)
            induction h6 : projectMemoryLayoutV2 pt (p :: ps) with
            | error e => rw [h6] at ha; injection ha
            | ok q =>
              exact match q, h6 with
              | (leafTy, d), h6 => by
                rw [h6] at ha
                dsimp only at ha
                induction h7 : (isPart pt d leafTy &&
                    MirTy.beq dstTy (.ref rm leafTy)) with
                | false => rw [h7] at ha; injection ha
                | true =>
                  rw [h7] at ha
                  injection ha with ha
                  injection ha with h8 h9
                  subst h8
                  subst h9
                  have hEqT := bool_and_right h7
                  have hD : dstTy = .ref rm leafTy :=
                    mirTy_beq_sound _ _ hEqT
                  exact match h.slot hty hst with
                  | ⟨sl, hl, v, hv, hAV⟩ => by
                    subst hv
                    induction (show ValOk B W (.ref sm pt) v from hAV).ref_inv with
                    | inl hS =>
                      exact match hS with
                      | ⟨w, g, q, len, hpt, _, _⟩ => by
                        subst hpt
                        induction p <;> injection h6
                    | inr hP =>
                      exact match hP with
                      | ⟨q, aid, hpv, hw, hpa, hPt⟩ => by
                        subst hpv
                        induction q with
                        | mk pa o pw =>
                          dsimp only at hw hpa hPt
                          subst hw
                          subst hpa
                          have hNow := hPt.ext h.ext
                          have hPart := hPt.part (bool_and_left h7)
                          have hLt := (hPart.ext h.ext).toNat_lt h.wf
                          have hNat := toNat_ofNat_lt hLt
                          have hV : ValOk B W (.ref rm leafTy) (.ptr
                              ⟨some aid, UInt64.ofNat (o.toNat + d),
                                .isize⟩) := by
                            refine ValOk.reborrow hG (ValOk.thin ?_)
                            rw [hNat]
                            exact hPart
                          refine ⟨.ptr ⟨some aid, UInt64.ofNat (o.toNat + d),
                            .isize⟩, ls, m, ?_, h, ?_⟩
                          · exact evalRef_fields hty hl hF hUA hDc hG hNow h6
                              hEqT (hV.ext h.ext).ref_refValid
                          · rw [hD]
                            exact hV
        | tag j i =>
          dsimp only at ha
          induction h3 : (Mutability.beq rm .shared &&
              isPayloadRef dstTy (.ref sm pt) pt (p :: ps) j i) with
          | false => rw [h3] at ha; injection ha
          | true =>
            rw [h3] at ha
            injection ha with ha
            injection ha with h4 h5
            subst h4
            subst h5
            induction rm with
            | «mut» => injection h3
            | shared =>
              exact match h.slot hty hst with
              | ⟨sl, hl, v, hv, hV, hT⟩ => by
                subst hv
                exact match isPayloadRef_ok h (vt := vt) hty hl hV hT h3 with
                | ⟨v', hE, hV'⟩ => by exact ⟨v', ls, m, hE, h, hV'⟩
        | _ => injection ha
      | _ => injection ha

end

end Anneal.AutoV2
