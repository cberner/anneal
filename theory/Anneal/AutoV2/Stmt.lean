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
public import Anneal.AutoV2.Shape
public import Anneal.AutoV2.Frame
public import Anneal.AutoV2.Load
public import Anneal.AutoV2.Operand
public import Anneal.AutoV2.Args
public import Anneal.AutoV2.Borrow
public import Anneal.AutoV2.Unsize
public import Anneal.AutoV2.Scalar
public import Anneal.AutoV2.ScalarRvalue
public import Anneal.AutoV2.SliceIndex
public import Anneal.AutoV2.Aggregate
public import Anneal.AutoV2.ConstRef
public import Anneal.AutoV2.Write
public import Anneal.AutoV2.Hazard

public section

/-!
# Statements (`Anneal.AutoV2.Stmt`)

`absStmt` runs one statement on an abstract frame. `absStmt_ok` shows that the
statement does not fault and that the resulting frame is described by the
result.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-! ## Rvalues -/

/-- Description of an rvalue of type `dstTy`, and the frame after it. -/
@[expose] noncomputable def absRvalue (tys : List MirTy) (st : List AS)
    (dstTy : MirTy) : Rvalue → Option (AV × List AS)
  | .use op => absUse tys st dstTy false op
  | .useRetag op => absUse tys st dstTy true op
  | .binaryOp op lhs rhs =>
    match absBinop tys st op lhs rhs with
    | some (t, r) => if MirTy.beq t dstTy then some r else none
    | none => none
  | .unaryOp .not op =>
    match absNot tys st op with
    | some (t, r) => if MirTy.beq t dstTy then some r else none
    | none => none
  | .unaryOp .ptrMetadata op => absMeta tys st dstTy op
  | .cast .intToInt op castTy =>
    if MirTy.beq castTy dstTy then absCast tys st op castTy else none
  | .cast .unsize op castTy =>
    if MirTy.beq castTy dstTy then absUnsize tys st op castTy else none
  | .discriminant place => absDiscr tys st dstTy place
  | .ref mu place => absRef tys st dstTy mu place
  | .fakeAddressOf place => absFake tys st dstTy place
  | .aggregateTuple ops => absTuple tys st dstTy ops
  | .aggregateStruct ty ops => absStruct tys st dstTy ty ops
  | .aggregateArray ty ops => absArray tys st dstTy ty ops
  | .aggregateRange ty op1 op2 => absRange tys st dstTy ty op1 op2
  | .aggregateRangeTo ty op =>
    absHalfRange tys st dstTy ty (.rangeTo (.int .isize false)) op
  | .aggregateRangeFrom ty op =>
    absHalfRange tys st dstTy ty (.rangeFrom (.int .isize false)) op
  | .aggregateOption i ty op => absOption tys st dstTy i ty op
  | _ => none

section
variable {W : WriteSet} {B : MemoryState} {tys : List MirTy} {st : List AS}
  {ls : List LocalSlot} {m : MemoryState}

theorem absRef_ok (h : FrameOk W B tys st ls m) {vt : List VTableDesc}
    {place : Place} {dstTy : MirTy} {rm : Mutability} {a : AV}
    {st' : List AS} (ha : absRef tys st dstTy rm place = some (a, st')) :
    RvalOk W B tys vt ls m dstTy (.ref rm place) a st' := by
  exact match place, ha with
  | ⟨k, proj⟩, ha => by
    induction hty : Trusted.MirSemantics.getElem? tys k with
    | none =>
      unfold absRef at ha
      dsimp only at ha
      rw [hty] at ha
      injection ha
    | some ty =>
      induction hst : Trusted.MirSemantics.getElem? st k with
      | none =>
        unfold absRef at ha
        dsimp only at ha
        rw [hty, hst] at ha
        injection ha
      | some s =>
        exact match proj, ha with
        | [], ha => by exact absRef_local_ok h hty hst ha
        | [.deref], ha => by exact absRef_deref_ok h hty hst ha
        | .deref :: p :: ps, ha => by exact absRef_fields_ok h hty hst ha
        | .field _ _ :: _, ha | .index _ :: _, ha
        | .constantIndex _ _ _ :: _, ha | .subslice _ _ _ :: _, ha
        | .downcast _ :: _, ha | .unsupported :: _, ha => by
          unfold absRef at ha
          dsimp only at ha
          rw [hty, hst] at ha
          injection ha

/-- `absRvalue` is sound. -/
theorem absRvalue_ok (hSup : LocalsSupported tys)
    (h : FrameOk W B tys st ls m) {vt : List VTableDesc} {rv : Rvalue}
    {dstTy : MirTy} {a : AV} {st' : List AS}
    (ha : absRvalue tys st dstTy rv = some (a, st')) :
    RvalOk W B tys vt ls m dstTy rv a st' := by
  induction rv with
  | use op => exact absUse_ok (retag := false) hSup h ha
  | useRetag op => exact absUse_ok (retag := true) hSup h ha
  | binaryOp op lhs rhs =>
    unfold absRvalue at ha
    dsimp only at ha
    induction h1 : absBinop tys st op lhs rhs with
    | none => rw [h1] at ha; injection ha
    | some r =>
      exact match r, h1 with
      | (t, a1, st1), h1 => by
        rw [h1] at ha
        dsimp only at ha
        induction h2 : MirTy.beq t dstTy with
        | false => rw [h2] at ha; injection ha
        | true =>
          rw [h2] at ha
          injection ha with ha
          injection ha with h3 h4
          subst h3
          subst h4
          have h5 := mirTy_beq_sound _ _ h2
          subst h5
          exact absBinop_ok hSup h h1
  | unaryOp op opnd =>
    induction op with
    | not =>
      unfold absRvalue at ha
      dsimp only at ha
      induction h1 : absNot tys st opnd with
      | none => rw [h1] at ha; injection ha
      | some r =>
        exact match r, h1 with
        | (t, a1, st1), h1 => by
          rw [h1] at ha
          dsimp only at ha
          induction h2 : MirTy.beq t dstTy with
          | false => rw [h2] at ha; injection ha
          | true =>
            rw [h2] at ha
            injection ha with ha
            injection ha with h3 h4
            subst h3
            subst h4
            have h5 := mirTy_beq_sound _ _ h2
            subst h5
            exact absNot_ok hSup h h1
    | ptrMetadata => exact absMeta_ok hSup h ha
    | _ => injection ha
  | cast kind opnd castTy =>
    induction kind with
    | intToInt =>
      unfold absRvalue at ha
      dsimp only at ha
      induction h2 : MirTy.beq castTy dstTy with
      | false => rw [h2] at ha; injection ha
      | true =>
        rw [h2] at ha
        have h5 := mirTy_beq_sound _ _ h2
        subst h5
        exact absCast_ok hSup h ha
    | unsize =>
      unfold absRvalue at ha
      dsimp only at ha
      induction h2 : MirTy.beq castTy dstTy with
      | false => rw [h2] at ha; injection ha
      | true =>
        rw [h2] at ha
        have h5 := mirTy_beq_sound _ _ h2
        subst h5
        exact absUnsize_ok hSup h ha
    | _ => injection ha
  | discriminant place => exact absDiscr_ok h ha
  | ref mu place => exact absRef_ok h ha
  | fakeAddressOf place => exact absFake_ok h ha
  | aggregateTuple ops => exact absTuple_ok hSup h ha
  | aggregateStruct ty ops => exact absStruct_ok hSup h ha
  | aggregateArray ty ops => exact absArray_ok hSup h ha
  | aggregateRange ty op1 op2 => exact absRange_ok hSup h ha
  | aggregateRangeTo ty op => exact absRangeTo_ok hSup h ha
  | aggregateRangeFrom ty op => exact absRangeFrom_ok hSup h ha
  | aggregateOption i ty op => exact absOption_ok hSup h ha
  | _ => injection ha

/-! ## Storage -/

/-- Ending or restarting the storage of a local. -/
theorem FrameOk.reset (h : FrameOk W B tys st ls m) {k : LocalId}
    {ty : MirTy} {s : AS} {sl : LocalSlot}
    (hty : Trusted.MirSemantics.getElem? tys k = some ty)
    (hsl : ∀ aid o, sl ≠ .indirect ⟨aid, o⟩)
    (hs : ∀ ls' m', SlotOk W B tys ls' m' ty s sl) :
    ∃ old ls' m', Trusted.MirSemantics.getElem? ls k = some old ∧
      Trusted.MirSemantics.setElem? ls k sl = some ls' ∧
      deallocateLocal m old = .ok m' ∧
      FrameOk W B tys (setSlot k s st) ls' m' := by
  exact match h.slots k ty hty with
  | ⟨s0, old, hst, hl, hOk⟩ => by
    exact match setElem?_spec sl hl with
    | ⟨ls', hSet, _, _, _⟩ => by
      have hKeep : (∀ mp, old ≠ .indirect mp) →
          ∃ old ls' m', Trusted.MirSemantics.getElem? ls k = some old ∧
            Trusted.MirSemantics.setElem? ls k sl = some ls' ∧
            deallocateLocal m old = .ok m' ∧
            FrameOk W B tys (setSlot k s st) ls' m' := by
        intro hn
        refine ⟨old, ls', m, hl, hSet, ?_,
          h.step hty hSet (.inl rfl) (fun aid o he => absurd he (hsl aid o))
            (hs _ _)⟩
        induction old with
        | indirect mp => exact absurd rfl (hn mp)
        | _ => rfl
      have hCell : ∀ {a : AV}, SlotOk W B tys ls m ty (.cell a) old →
          ∃ old ls' m', Trusted.MirSemantics.getElem? ls k = some old ∧
            Trusted.MirSemantics.setElem? ls k sl = some ls' ∧
            deallocateLocal m old = .ok m' ∧
            FrameOk W B tys (setSlot k s st) ls' m' := by
        intro a hc
        exact match hc with
        | ⟨_, aid, al, lay, v, hv, hal, hLive, hMut, _⟩ => by
          subst hv
          exact match deallocateStack_ok h.wf hal hLive hMut with
          | ⟨m', hD, hu⟩ => by
            refine ⟨_, ls', m', hl, hSet, hD, h.step hty hSet
              (.inr ⟨aid, dead al, hu, (h.wf aid al hal).2,
                h.fresh k aid 0 hl, fun j o hne hc =>
                  hne (h.apart j k aid o 0 hc hl)⟩)
              (fun aid o he => absurd he (hsl aid o)) (hs _ _)⟩
      induction s0 with
      | dead =>
        exact hKeep fun mp hc => by rw [show old = _ from hOk] at hc; cases hc
      | raw =>
        exact match hOk with
        | ⟨_, ho⟩ => hKeep fun mp hc => by rw [ho] at hc; injection hc
      | junk => exact hKeep hOk
      | part _ _ =>
        exact match hOk with
        | ⟨_, _, _, _, _, h2, _⟩ =>
          hKeep fun mp hc => by rw [h2] at hc; injection hc
      | val a =>
        exact match hOk with
        | ⟨v, hv, _⟩ => by exact hKeep fun mp hc => by rw [hv] at hc; cases hc
      | cell a => exact hCell hOk
      | either a =>
        induction hOk.split with
        | inl hVal =>
          exact match hVal with
          | ⟨v, hv, _⟩ => by exact hKeep fun mp hc => by rw [hv] at hc; cases hc
        | inr hc => exact hCell hc

/-! ## Assignment -/

/-- Overwriting a local that lives in memory. -/
theorem FrameOk.store_cell (h : FrameOk W B tys st ls m) {k : LocalId}
    {ty : MirTy} {a0 a : AV} {v : Val}
    (hty : Trusted.MirSemantics.getElem? tys k = some ty)
    (hst : Trusted.MirSemantics.getElem? st k = some (.cell a0))
    (hB : isBorrowable ty = true) (hs : a.isSimple = true)
    (hv : AVOk W B tys ls ty a v) :
    ∃ aid m', Trusted.MirSemantics.getElem? ls k =
        some (.indirect ⟨aid, 0⟩) ∧
      storeIndirectV2 m ty ⟨aid, 0⟩ v = .ok m' ∧
      FrameOk W B tys (setSlot k (.cell a) st) ls m' := by
  exact match h.slot hty hst, cell_codec (isBorrowable_inv hB).1 hv.check with
  | ⟨sl, hl, _, aid, al, lay, v0, hsl, hal, hLive, hMut, hLay, hAl, hLen, _,
      _⟩, ⟨lay', bs, hLay', hEnc, hbs, hDec⟩ => by
    subst hsl
    rw [hLay] at hLay'
    injection hLay' with hLay'
    subst hLay'
    exact match writeBytes_ok (bs := bs) h.wf hal hLive hMut
          (isAligned_zero hAl)
        (by rw [Nat.zero_add, hbs, hLen]; exact Nat.le_refl _) with
    | ⟨m', hW, hOr⟩ => by
      have hStore : storeIndirectV2 m ty ⟨aid, 0⟩ v = .ok m' := by
        unfold storeIndirectV2
        rw [hLay]
        dsimp only
        rw [hEnc]
        exact hW
      refine ⟨aid, m', hl, hStore, ?_⟩
      have hNo : ∀ j o, j ≠ k → Trusted.MirSemantics.getElem? ls j ≠
          some (.indirect ⟨aid, o⟩) := fun j o hne hc =>
        hne (h.apart j k aid o 0 hc hl)
      have hSl : ∀ aid' o, LocalSlot.indirect ⟨aid, 0⟩ = .indirect ⟨aid', o⟩ →
          look B aid' = none ∧ ∀ j o', j ≠ k →
            Trusted.MirSemantics.getElem? ls j ≠
              some (.indirect ⟨aid', o'⟩) := fun aid' o he => by
        injection he with he
        injection he with he _
        subst he
        exact ⟨h.fresh k aid 0 hl, hNo⟩
      induction hOr with
      | inl hzero =>
        exact match hzero with
        | ⟨hz, he⟩ => by
          subst he
          refine h.step hty (setElem?_self hl) (.inl rfl) hSl
            ⟨hs, aid, al, lay, v, rfl, hal, hLive, hMut, hLay, hAl, hLen, ?_,
              hv⟩
          have hNil : ∀ {xs : List AllocByte}, xs.length = 0 → xs = [] := by
            intro xs hx
            cases xs with
            | nil => rfl
            | cons x xs => injection hx
          rw [hNil (hLen.trans (hbs.symm.trans hz))]
          rw [hNil hz] at hDec
          exact hDec
      | inr hu =>
        have hBytes : (splice al 0 bs).bytes = bs :=
          splice_all (hLen.trans hbs.symm)
        refine h.step hty (setElem?_self hl)
          (.inr ⟨aid, splice al 0 bs, hu, ?_, h.fresh k aid 0 hl, hNo⟩) hSl
          ⟨hs, aid, splice al 0 bs, lay, v, rfl, hu.same, hLive, hMut, hLay,
            hAl, ?_, ?_, hv⟩
        · rw [hBytes, hbs, ← hLen]
          exact (h.wf aid al hal).2
        · rw [hBytes, hbs]
        · rw [hBytes]
          exact hDec

/-- The frame after an assignment through the reference in local `k`, whose
projections after the dereference are `rest`. Only an integer that the frame
may write is supported. -/
@[expose] noncomputable def absDerefStore (tys : List MirTy) (st : List AS)
    (dst : Place) (rest : List ProjectionElem) (rv : Rvalue) :
    Option (List AS) :=
  match Trusted.MirSemantics.getElem? tys dst.localId,
      Trusted.MirSemantics.getElem? st dst.localId,
      placeStaticTyV2 tys dst with
  | some ty, some (.val .any), some dstTy =>
    match asRef ty with
    | some (.mut, pt) =>
      match projectMemoryLayoutV2 pt rest with
      | .ok (leafTy, d) =>
        if allFields rest && MirTy.beq leafTy dstTy && (asInt leafTy).isSome &&
            isPart pt d leafTy &&
            (rest.isEmpty ||
              (underAlignedPlaceAlignV2 ty (.deref :: rest)).isNone) &&
            noHazard tys st none dstTy rv then
          match absRvalue tys st dstTy rv with
          | some (_, st1) => some st1
          | none => none
        else none
      | .error _ => none
    | _ => none
  | _, _, _ => none

/-- The frame after an assignment to an element of a slice. -/
@[expose] noncomputable def absSliceStore (tys : List MirTy) (st : List AS)
    (dst : Place) (rv : Rvalue) : Option (List AS) :=
  match Trusted.MirSemantics.getElem? tys dst.localId,
      Trusted.MirSemantics.getElem? st dst.localId with
  | some ty, some s =>
    match sliceElem tys st dst.localId ty s dst.projection with
    | some (.mut, w, g) =>
      if noHazard tys st none (.int w g) rv then
        match absRvalue tys st (.int w g) rv with
        | some (_, st1) => some st1
        | none => none
      else none
    | _ => none
  | _, _ => none

/-- The frame after an assignment to an element of an array behind a `&mut`. -/
@[expose] noncomputable def absArrayStore (tys : List MirTy) (st : List AS)
    (dst : Place) (rest : List ProjectionElem) (rv : Rvalue) :
    Option (List AS) :=
  match Trusted.MirSemantics.getElem? tys dst.localId,
      Trusted.MirSemantics.getElem? st dst.localId,
      placeStaticTyV2 tys dst with
  | some ty, some (.val .any), some dstTy =>
    match asRef ty with
    | some (.mut, pt) =>
      match arrayElem tys st ty pt rest with
      | some (w, s) =>
        if MirTy.beq (.int w s) dstTy && noHazard tys st none dstTy rv then
          match absRvalue tys st dstTy rv with
          | some (_, st1) => some st1
          | none => none
        else none
      | none => none
    | _ => none
  | _, _, _ => none

/-- The frame after storing a value described by `a` in local `k`. -/
@[expose] noncomputable def absStore (st : List AS) (k : LocalId)
    (ty : MirTy) (a : AV) : Option (List AS) :=
  match Trusted.MirSemantics.getElem? st k, a.forget k with
  | some .raw, some a' => some (setSlot k (.val a') st)
  | some (.val _), some a' => some (setSlot k (.val a') st)
  | some (.cell _), some a' =>
    if a'.isSimple && isBorrowable ty then some (setSlot k (.cell a') st)
    else none
  | _, _ => none

/-- `absStore` is sound. -/
theorem absStore_ok (h : FrameOk W B tys st ls m) {k : LocalId} {ty : MirTy}
    {a : AV} {v : Val} {st' : List AS}
    (hty : Trusted.MirSemantics.getElem? tys k = some ty)
    (hv : AVOk W B tys ls ty a v) (ha : absStore st k ty a = some st') :
    ∃ ls' m', writePlaceDestV2 ls m (.local k) ty v = .ok (ls', m') ∧
      FrameOk W B tys st' ls' m' := by
  have hc := hv.check
  unfold absStore at ha
  induction hst : Trusted.MirSemantics.getElem? st k with
  | none => rw [hst] at ha; injection ha
  | some s =>
    induction hf : a.forget k with
    | none => rw [hst, hf] at ha; induction s <;> injection ha
    | some a' =>
      rw [hst, hf] at ha
      exact match h.slot hty hst with
      | ⟨sl, hl, hOk⟩ => by
        have hImm : ∀ o, sl = .immediate o →
            ∃ ls' m', writePlaceDestV2 ls m (.local k) ty v = .ok (ls', m') ∧
              FrameOk W B tys (setSlot k (.val a') st) ls' m' := by
          intro o ho
          subst ho
          exact match setElem?_spec (LocalSlot.immediate (some v)) hl with
          | ⟨ls', hSet, _, hOther, _⟩ => by
            refine ⟨ls', m, ?_, h.assign hty hSet (fun _ _ he => by cases he)
              ⟨v, rfl, hv.forget hOther hf⟩⟩
            unfold writePlaceDestV2
            rw [hc]
            dsimp only
            rw [hl]
            dsimp only
            rw [hSet]
            rfl
        induction s with
        | raw =>
          injection ha with ha
          subst ha
          exact match hOk with
          | ⟨o, ho⟩ => hImm o ho
        | val b =>
          injection ha with ha
          subst ha
          exact match hOk with
          | ⟨u, hu, _⟩ => by exact hImm (some u) hu
        | cell b =>
          dsimp only at ha
          induction hg : (a'.isSimple && isBorrowable ty) with
          | false => rw [hg] at ha; injection ha
          | true =>
            rw [hg] at ha
            injection ha with ha
            subst ha
            have hv' : AVOk W B tys ls ty a' v :=
              hv.forget (fun _ _ => rfl) hf
            exact match h.store_cell hty hst (bool_and_right hg)
                  (bool_and_left hg)
                hv' with
            | ⟨aid, m', hl', hS, hF⟩ => by
              refine ⟨ls, m', ?_, hF⟩
              unfold writePlaceDestV2
              rw [hc]
              dsimp only
              rw [hl']
              change (match storeIndirectV2 m ty ⟨aid, 0⟩ v with
                | .ok mem1 => Except.ok (ls, mem1)
                | .error k => Except.error k) = _
              rw [hS]
        | _ => injection ha

/-- A store at a displacement from a valid `&mut`. -/
theorem FrameOk.store_part (h : FrameOk W B tys st ls m) {pt : MirTy}
    {w : IntWidth} {s : Bool} {aid : AllocId} {o : UInt64} {d : Nat}
    {wd : IntWidth} {v : Val} (hp : PointsTo B W true pt aid o.toNat)
    (hLeaf : PointsTo B W true (.int w s) aid (o.toNat + d))
    (hv : checkValV2 v (.int w s) = true) {lay : LayoutData}
    (hLay : layoutOfTyV2 pt = some lay) :
    ∃ m', writePlaceDestV2 ls m
        (.derefProjected pt lay (.int w s) d ⟨some aid, o, wd⟩) (.int w s) v =
          .ok (ls, m') ∧ FrameOk W B tys st ls m' := by
  exact match h.store_int hLeaf hv, (hp.ext h.ext).alloc with
  | ⟨m', hS, hF⟩, ⟨a, lay', hLay', _, ha, hl, hm, hal, hb⟩ => by
    rw [hLay] at hLay'
    injection hLay' with hLay'
    subst hLay'
    refine ⟨m', ?_, hF⟩
    have hf : findAllocation aid m.allocations = some a := ha
    have hIB : isInBounds a o.toNat lay.size = true := nat_ble_true hb
    unfold writePlaceDestV2
    rw [hv]
    dsimp only
    rw [hf]
    dsimp only
    rw [hl, hIB, hal]
    change (match storeIndirectV2 m (.int w s) ⟨aid, o.toNat + d⟩ v with
      | .ok mem1 => Except.ok (ls, mem1)
      | .error k => Except.error k) = _
    rw [hS]

/-- A store through a valid `&mut` to an integer. -/
theorem FrameOk.store_deref (h : FrameOk W B tys st ls m)
    {w : IntWidth} {s : Bool} {aid : AllocId} {o : UInt64}
    {wd : IntWidth} {v : Val} (hp : PointsTo B W true (.int w s) aid o.toNat)
    (hv : checkValV2 v (.int w s) = true) :
    ∃ m', writePlaceDestV2 ls m
        (.deref (.int w s) (intLayout w) ⟨some aid, o, wd⟩) (.int w s) v =
          .ok (ls, m') ∧ FrameOk W B tys st ls m' := by
  exact match h.store_int hp hv, (hp.ext h.ext).alloc with
  | ⟨m', hS, hF⟩, ⟨a, lay', _, _, ha, hl, hm, _, _⟩ => by
    refine ⟨m', ?_, hF⟩
    have hf : findAllocation aid m.allocations = some a := ha
    unfold writePlaceDestV2
    rw [hv]
    dsimp only
    rw [hf]
    dsimp only
    rw [hl, hm rfl]
    have hG : (Nat.blt 0 (intLayout w).size &&
        (!true || !Mutability.beq .mut .mut)) = false := by
      induction w <;> rfl
    rw [hG]
    change (match storeIndirectV2 m (.int w s) ⟨aid, o.toNat⟩ v with
      | .ok mem1 => Except.ok (ls, mem1)
      | .error k => Except.error k) = _
    rw [hS]

theorem bool_and5 {a b c d e f : Bool}
    (h : (a && b && c && d && e && f) = true) :
    a = true ∧ b = true ∧ c = true ∧ d = true ∧ e = true ∧ f = true :=
  have h5 := bool_and_left h
  have h4 := bool_and_left h5
  have h3 := bool_and_left h4
  have h2 := bool_and_left h3
  ⟨bool_and_left h2, bool_and_right h2, bool_and_right h3, bool_and_right h4,
    bool_and_right h5, bool_and_right h⟩

/-- The destination of a store through a reference. -/
theorem resolve_store {k : LocalId} {pt dstTy : MirTy} {aid : AllocId}
    {o : UInt64} {wd : IntWidth} {lay : LayoutData} {d : Nat}
    {rest : List ProjectionElem}
    (hty : Trusted.MirSemantics.getElem? tys k = some (.ref .mut pt))
    (hl : Trusted.MirSemantics.getElem? ls k =
      some (.immediate (some (.ptr ⟨some aid, o, wd⟩))))
    (hU : isUnsizedTy pt = false) (hLay : layoutOfTyV2 pt = some lay)
    (hL : projectMemoryLayoutV2 pt rest = .ok (dstTy, d))
    (hF : allFields rest = true) (hB : MirTy.beq dstTy dstTy = true)
    (hUA : (rest.isEmpty || (underAlignedPlaceAlignV2 (.ref .mut pt)
      (.deref :: rest)).isNone) = true) :
    (rest = [] ∧ resolvePlaceDestV2 tys ls m ⟨k, .deref :: rest⟩ dstTy =
        .ok (.deref pt lay ⟨some aid, o, wd⟩)) ∨
      resolvePlaceDestV2 tys ls m ⟨k, .deref :: rest⟩ dstTy =
        .ok (.derefProjected pt lay dstTy d ⟨some aid, o, wd⟩) := by
  have hRes := resolve_deref_fields (tys := tys) (ls := ls) (m := m) rest hF
  cases rest with
  | nil =>
    refine .inl ⟨rfl, ?_⟩
    injection hL with hL
    injection hL with hL _
    subst hL
    unfold resolvePlaceDestV2
    dsimp only
    rw [hRes]
    dsimp only
    rw [hty, hl]
    dsimp only
    rw [hU, hB, hLay]
    rfl
  | cons p ps =>
    refine .inr ?_
    have hUA' := eq_none_of_isNone hUA
    unfold resolvePlaceDestV2
    dsimp only
    rw [hRes]
    dsimp only
    rw [hty, hl]
    dsimp only
    rw [hU, hLay, hL]
    dsimp only
    rw [hB, hUA']
    rfl

/-- What a sound transfer of an assignment through a reference provides. -/
@[expose] def StoreOk (W : WriteSet) (B : MemoryState) (tys : List MirTy)
    (vt : List VTableDesc) (ls : List LocalSlot) (m : MemoryState)
    (dst : Place) (rv : Rvalue) (st' : List AS) : Prop :=
  ∃ dstTy dest v ls1 m1 ls2 m2,
    placeStaticTyV2 tys dst = some dstTy ∧
    resolvePlaceDestV2 tys ls m dst dstTy = .ok dest ∧
    evalRvalueV2 tys ls m dstTy rv vt = .ok (v, ls1, m1) ∧
    writePlaceDestV2 ls1 m1 dest dstTy v = .ok (ls2, m2) ∧
    checkAssignCopyHazardV2 tys ls m dest dstTy rv = .ok () ∧
    FrameOk W B tys st' ls2 m2

/-- `absSliceStore` is sound. -/
theorem absSliceStore_ok (hSup : LocalsSupported tys)
    (h : FrameOk W B tys st ls m) {vt : List VTableDesc} {k : LocalId}
    {rest : List ProjectionElem} {rv : Rvalue} {st' : List AS}
    (ha : absSliceStore tys st ⟨k, .deref :: rest⟩ rv = some st') :
    StoreOk W B tys vt ls m ⟨k, .deref :: rest⟩ rv st' := by
  unfold absSliceStore at ha
  dsimp only at ha
  induction hty : Trusted.MirSemantics.getElem? tys k with
  | none => rw [hty] at ha; injection ha
  | some ty =>
    induction hst : Trusted.MirSemantics.getElem? st k with
    | none => rw [hty, hst] at ha; injection ha
    | some s =>
      rw [hty, hst] at ha
      dsimp only at ha
      induction he : sliceElem tys st k ty s (.deref :: rest) with
      | none => rw [he] at ha; injection ha
      | some r =>
        exact match r, he with
        | (.shared, w, g), he => by rw [he] at ha; injection ha
        | (.mut, w, g), he => by
          rw [he] at ha
          dsimp only at ha
          induction hz : noHazard tys st none (.int w g) rv with
          | false => rw [hz] at ha; injection ha
          | true =>
            rw [hz] at ha
            induction h1 : absRvalue tys st (.int w g) rv with
            | none => rw [h1] at ha; injection ha
            | some r1 =>
              exact match r1, h1 with
              | (a1, st1), h1 => by
                rw [h1] at ha
                injection ha with ha
                subst ha
                exact match rest, he with
                | [], he => by injection he
                | .field _ _ :: _, he => by injection he
                | .deref :: _, he => by injection he
                | .constantIndex _ _ _ :: _, he => by injection he
                | .subslice _ _ _ :: _, he => by injection he
                | .downcast _ :: _, he => by injection he
                | .unsupported :: _, he => by injection he
                | .index _ :: _ :: _, he => by injection he
                | [.index l], he => by
                  exact match h.slot hty hst, absRvalue_ok (vt := vt) hSup h
                      h1 with
                  | ⟨sl, hl, hOk⟩, ⟨v, ls1, m1, hE, hF1, hAV⟩ => by
                    exact match sliceElem_addr h hty hl hOk he with
                    | ⟨q, len, aid, i, hT, hsl, hRes, hP, hAddr⟩ => by
                      subst hT
                      subst hsl
                      exact match hF1.store_int hP hAV.check,
                          (hP.ext hF1.ext).alloc with
                      | ⟨m2, hS, hF2⟩, ⟨a, _, _, _, hal, hLive, _⟩ => by
                        refine ⟨.int w g, .derefSlice (.int w g) aid
                          (q.offsetBytes.toNat + i * (intLayout w).size), v,
                          ls1, m1, ls1, m2, ?_, ?_, hE, ?_, noHazard_deref hz,
                          hF2⟩
                        · unfold placeStaticTyV2 placeProjectedTyV2
                          dsimp only
                          rw [hty]
                          rfl
                        · have hRes' : resolveIndexProjsV2 tys ls m
                              [.deref, .index l] =
                              .ok [.deref, .constantIndex i (i + 1) false] := by
                            change consResolvedProjV2 .deref
                              (resolveIndexProjsV2 tys ls m [.index l]) = _
                            rw [hRes]
                            rfl
                          unfold resolvePlaceDestV2
                          dsimp only
                          rw [hRes']
                          dsimp only
                          rw [hty, hl]
                          dsimp only
                          change (match sliceElemAddrV2 m (.int w g) q
                              len.toNat [.constantIndex i (i + 1) false] with
                            | .error k => Except.error k
                            | .ok (leafTy, aid, off) => _) = _
                          rw [hAddr]
                          dsimp only
                          rw [mirTy_beq_refl]
                          rfl
                        · have hf : findAllocation aid m1.allocations =
                            some a := hal
                          unfold writePlaceDestV2
                          rw [hAV.check]
                          dsimp only
                          rw [hf]
                          dsimp only
                          rw [hLive]
                          change (match storeIndirectV2 m1 (.int w g)
                              ⟨aid, q.offsetBytes.toNat +
                                i * (intLayout w).size⟩ v with
                            | .ok mem1 => Except.ok (ls1, mem1)
                            | .error k => Except.error k) = _
                          rw [hS]

/-- `absArrayStore` is sound. -/
theorem absArrayStore_ok (hSup : LocalsSupported tys)
    (h : FrameOk W B tys st ls m) {vt : List VTableDesc} {k : LocalId}
    {rest : List ProjectionElem} {rv : Rvalue} {st' : List AS}
    (ha : absArrayStore tys st ⟨k, .deref :: rest⟩ rest rv = some st') :
    StoreOk W B tys vt ls m ⟨k, .deref :: rest⟩ rv st' := by
  unfold absArrayStore at ha
  dsimp only at ha
  induction hty : Trusted.MirSemantics.getElem? tys k with
  | none => rw [hty] at ha; injection ha
  | some ty =>
    induction hst : Trusted.MirSemantics.getElem? st k with
    | none => rw [hty, hst] at ha; injection ha
    | some sk =>
      induction hD : placeStaticTyV2 tys ⟨k, .deref :: rest⟩ with
      | none =>
        rw [hty, hst, hD] at ha
        induction sk with
        | val a => induction a <;> injection ha
        | _ => injection ha
      | some dstTy =>
        rw [hty, hst, hD] at ha
        induction sk with
        | val a =>
          induction a with
          | any =>
            dsimp only at ha
            induction hr : asRef ty with
            | none => rw [hr] at ha; injection ha
            | some q =>
              exact match q, hr, h.slot hty hst with
              | (.shared, pt), hr, _ => by rw [hr] at ha; injection ha
              | (.mut, pt), hr, ⟨sl, hl, vp, hsl, hP⟩ => by
                rw [hr] at ha
                dsimp only at ha
                have hT := asRef_eq hr
                subst hT
                subst hsl
                induction he : arrayElem tys st (.ref .mut pt) pt rest with
                | none => rw [he] at ha; injection ha
                | some r =>
                  exact match r, he with
                  | (w, s), he => by
                    rw [he] at ha
                    dsimp only at ha
                    induction hg : (MirTy.beq (.int w s) dstTy &&
                        noHazard tys st none dstTy rv) with
                    | false => rw [hg] at ha; injection ha
                    | true =>
                      rw [hg] at ha
                      have hB := mirTy_beq_sound _ _ (bool_and_left hg)
                      subst hB
                      induction h1 : absRvalue tys st (.int w s) rv with
                      | none => rw [h1] at ha; injection ha
                      | some r1 =>
                        exact match r1, h1 with
                        | (a1, st1), h1 => by
                          rw [h1] at ha
                          injection ha with ha
                          subst ha
                          have hP' : ValOk B W (.ref .mut pt) vp := hP
                          exact match arrayElem_ok h he,
                            absRvalue_ok (vt := vt) hSup h h1 with
                          | ⟨rest', d, hRes, hNe, hL, hUA, hTo⟩,
                            ⟨v, ls1, m1, hE, hF1, hAV⟩ => by
                            induction hP'.ref_inv with
                            | inl hS =>
                              exact match hS with
                              | ⟨_, _, _, _, ht, _⟩ => by
                                subst ht
                                rw [arrayElem_slice] at he
                                injection he
                            | inr hS =>
                              exact match hS with
                              | ⟨⟨_, o, wd⟩, aid, hv, _, hId, hPt⟩ => by
                                subst hv
                                dsimp only at hId
                                subst hId
                                exact match hPt.alloc, hPt.supported with
                                | ⟨_, lay, hLay, _⟩, ⟨_, _, hpl⟩ => by
                                  exact match hF1.store_part (wd := wd) hPt
                                      (hTo hPt) hAV.check hLay with
                                  | ⟨m2, hW, hF2⟩ => by
                                    refine ⟨.int w s, _, v, ls1, m1, ls1, m2,
                                      hD, ?_, hE, hW, noHazard_deref
                                        (bool_and_right hg), hF2⟩
                                    have hRes' : resolveIndexProjsV2 tys ls m
                                        (.deref :: rest) =
                                        .ok (.deref :: rest') := by
                                      change consResolvedProjV2 .deref
                                        (resolveIndexProjsV2 tys ls m rest) = _
                                      rw [hRes]
                                      rfl
                                    cases rest' with
                                    | nil => injection hNe
                                    | cons p ps =>
                                      unfold resolvePlaceDestV2
                                      dsimp only
                                      rw [hRes']
                                      dsimp only
                                      rw [hty, hl]
                                      dsimp only
                                      rw [isUnsized_of_leaves hpl, hLay, hL]
                                      dsimp only
                                      rw [mirTy_beq_refl, hUA]
                                      rfl
          | _ => injection ha
        | _ => injection ha

/-- `absDerefStore` is sound. -/
theorem absDerefStore_ok (hSup : LocalsSupported tys)
    (h : FrameOk W B tys st ls m) {vt : List VTableDesc} {k : LocalId}
    {rest : List ProjectionElem} {rv : Rvalue} {st' : List AS}
    (ha : absDerefStore tys st ⟨k, .deref :: rest⟩ rest rv = some st') :
    StoreOk W B tys vt ls m ⟨k, .deref :: rest⟩ rv st' := by
  unfold StoreOk
  unfold absDerefStore at ha
  dsimp only at ha
  induction hty : Trusted.MirSemantics.getElem? tys k with
  | none => rw [hty] at ha; injection ha
  | some ty =>
    induction hst : Trusted.MirSemantics.getElem? st k with
    | none => rw [hty, hst] at ha; injection ha
    | some s =>
      induction hD : placeStaticTyV2 tys ⟨k, .deref :: rest⟩ with
      | none =>
        rw [hty, hst, hD] at ha
        induction s with
        | val a => induction a <;> injection ha
        | _ => injection ha
      | some dstTy =>
        rw [hty, hst, hD] at ha
        induction s with
        | val a =>
          induction a with
          | any =>
            dsimp only at ha
            induction hr : asRef ty with
            | none => rw [hr] at ha; injection ha
            | some q =>
              exact match q, hr with
              | (.shared, pt), hr => by rw [hr] at ha; injection ha
              | (.mut, pt), hr => by
                rw [hr] at ha
                dsimp only at ha
                induction hL : projectMemoryLayoutV2 pt rest with
                | error e => rw [hL] at ha; injection ha
                | ok z =>
                  exact match z, hL with
                  | (leafTy, d), hL => by
                    rw [hL] at ha
                    dsimp only at ha
                    induction hg : (allFields rest && MirTy.beq leafTy dstTy &&
                        (asInt leafTy).isSome && isPart pt d leafTy &&
                        (rest.isEmpty ||
                          (underAlignedPlaceAlignV2 ty
                            (.deref :: rest)).isNone) &&
                        noHazard tys st none dstTy rv) with
                    | false => rw [hg] at ha; injection ha
                    | true =>
                      rw [hg] at ha
                      induction h1 : absRvalue tys st dstTy rv with
                      | none => rw [h1] at ha; injection ha
                      | some r =>
                        exact match r, h1 with
                        | (a1, st1), h1 => by
                          rw [h1] at ha
                          injection ha with ha
                          subst ha
                          exact match bool_and5 hg, absRvalue_ok (vt := vt) hSup
                              h h1 with
                          | ⟨hF, hBeq, hInt, hPart, hUA, hHaz⟩,
                            ⟨v, ls1, m1, hE, hF1, hAV⟩ => by
                            have hT := asRef_eq hr
                            subst hT
                            have hT2 := mirTy_beq_sound _ _ hBeq
                            subst hT2
                            exact match isSome_inv hInt, h.slot hty hst with
                            | ⟨w, s, hW⟩, ⟨sl, hl, vp, hsl, hP⟩ => by
                              subst hW
                              subst hsl
                              have hP' : ValOk B W (.ref .mut pt) vp := hP
                              induction hP'.ref_inv with
                              | inl hS =>
                                exact match hS with
                                | ⟨_, _, _, _, ht, _⟩ => by
                                  subst ht
                                  cases rest with
                                  | nil =>
                                    injection hL with hL
                                    injection hL with hL _
                                    injection hL
                                  | cons p ps => induction p <;> injection hL
                              | inr hS =>
                                exact match hS with
                                | ⟨⟨_, o, wd⟩, aid, hv, _, hId, hPt⟩ => by
                                  subst hv
                                  dsimp only at hId
                                  subst hId
                                  exact match hPt.alloc, hPt.supported with
                                  | ⟨_, lay, hLay, _⟩, ⟨_, _, hpl⟩ => by
                                    exact match resolve_store (m := m) hty hl
                                        (isUnsized_of_leaves hpl) hLay hL hF
                                        hBeq hUA with
                                    | .inl ⟨hNil, hR⟩ => by
                                      subst hNil
                                      injection hL with hL
                                      injection hL with hL hd
                                      subst hL
                                      injection hLay with hLay
                                      subst hLay
                                      exact match hF1.store_deref (wd := wd) hPt
                                          hAV.check with
                                      | ⟨m2, hW, hF2⟩ => by
                                        exact ⟨_, _, v, ls1, m1, ls1, m2, rfl,
                                          hR, hE, hW, noHazard_deref hHaz,
                                          hF2⟩
                                    | .inr hR => by
                                      exact match hF1.store_part (wd := wd) hPt
                                          (hPt.part hPart) hAV.check hLay with
                                      | ⟨m2, hW, hF2⟩ => by
                                        exact ⟨_, _, v, ls1, m1, ls1, m2, rfl,
                                          hR, hE, hW, noHazard_deref hHaz,
                                          hF2⟩
          | _ => injection ha
        | _ => injection ha

end

/-! ## Statements -/

/-- The frame after one statement, if a rule applies to `st`. -/
@[expose] noncomputable def tryStmt (tys : List MirTy) (st : List AS) :
    StatementKind → Option (List AS)
  | .nop => some st
  | .storageLive k =>
    match Trusted.MirSemantics.getElem? tys k with
    | some ty => some (setSlot k (liveAS ty) st)
    | none => none
  | .storageDead k =>
    match Trusted.MirSemantics.getElem? tys k with
    | some _ => if Nat.beq k 0 then none else some (setSlot k .dead st)
    | none => none
  | .placeMention place =>
    match absPlace tys st place with
    | some (ty, _) => if placeMentionZstDerefV2 place ty then none else some st
    | none => if isEnumPlace tys st place then some st else none
  | .assign dst rv =>
    match dst.projection with
    | [] =>
      match Trusted.MirSemantics.getElem? tys dst.localId with
      | none => none
      | some ty =>
        match (match isConstRef ty rv with
          | true => some (constAV ty rv, st)
          | false => absRvalue tys st ty rv) with
        | none => none
        | some (a, st1) =>
          if noHazard tys st (some dst.localId) ty rv then
            absStore st1 dst.localId ty a
          else none
    | .deref :: rest =>
      match absDerefStore tys st dst rest rv with
      | some st' => some st'
      | none =>
        match absSliceStore tys st dst rv with
        | some st' => some st'
        | none => absArrayStore tys st dst rest rv
    | _ => none
  | _ => none

/-- The state after a statement of `frame`. -/
@[expose] def afterStmt (frame : FrameState) (cm : CallerMemory)
    (ls : List LocalSlot) (m : MemoryState) : State where
  frames := [{ frame with stmtIdx := frame.stmtIdx + 1, locals := ls }]
  callerMem := cm
  mem := m

/-- `tryStmt` is sound. A reference to a constant lets the snapshot grow. -/
theorem tryStmt_ok {W : WriteSet} {B m : MemoryState} {body : Body}
    {frame : FrameState} {st st' : List AS} {stmt : StatementKind}
    (cm : CallerMemory) (hSup : LocalsSupported body.locals)
    (h : FrameOk W B body.locals st frame.locals m)
    (ha : tryStmt body.locals st stmt = some st') :
    ∃ B' ls' m', Grown W B B' ∧ evalStatementV2 body frame m cm stmt =
        .step (afterStmt frame cm ls' m') ∧
      FrameOk W B' body.locals st' ls' m' := by
  induction stmt with
  | nop =>
    injection ha with ha
    subst ha
    exact ⟨B, frame.locals, m, .inl rfl, rfl, h⟩
  | storageLive k =>
    unfold tryStmt at ha
    dsimp only at ha
    induction hty : Trusted.MirSemantics.getElem? body.locals k with
    | none => rw [hty] at ha; injection ha
    | some ty =>
      rw [hty] at ha
      injection ha with ha
      subst ha
      exact match h.reset hty (liveSlot_ne_indirect ty)
          (fun _ _ => liveSlot_ok ty) with
      | ⟨old, ls', m', hl, hSet, hD, hF⟩ => by
        refine ⟨B, ls', m', .inl rfl, ?_, hF⟩
        unfold evalStatementV2
        dsimp only
        rw [hty, hl]
        dsimp only
        rw [hSet]
        dsimp only
        rw [hD]
        rfl
  | storageDead k =>
    unfold tryStmt at ha
    dsimp only at ha
    induction hty : Trusted.MirSemantics.getElem? body.locals k with
    | none => rw [hty] at ha; injection ha
    | some ty =>
      rw [hty] at ha
      dsimp only at ha
      induction hz : Nat.beq k 0 with
      | true => rw [hz] at ha; injection ha
      | false =>
        rw [hz] at ha
        injection ha with ha
        subst ha
        exact match h.reset (s := .dead) (sl := .dead) hty
            (fun _ _ hc => by injection hc) (fun _ _ => rfl) with
        | ⟨old, ls', m', hl, hSet, hD, hF⟩ => by
          refine ⟨B, ls', m', .inl rfl, ?_, hF⟩
          unfold evalStatementV2
          dsimp only
          rw [hz, hl]
          dsimp only
          rw [hSet]
          dsimp only
          rw [hD]
          rfl
  | placeMention place =>
    unfold tryStmt at ha
    dsimp only at ha
    induction h1 : absPlace body.locals st place with
    | none =>
      rw [h1] at ha
      dsimp only at ha
      induction h2 : isEnumPlace body.locals st place with
      | false => rw [h2] at ha; injection ha
      | true =>
        rw [h2] at ha
        injection ha with ha
        subst ha
        exact match isEnumPlace_ok h h2 with
        | ⟨ty, v, hv, hz⟩ => by
          refine ⟨B, frame.locals, m, .inl rfl, ?_, h⟩
          unfold evalStatementV2
          dsimp only
          rw [hv]
          dsimp only
          rw [hz]
          rfl
    | some r =>
      exact match r, h1 with
      | (ty, a), h1 => by
        rw [h1] at ha
        dsimp only at ha
        induction hz : placeMentionZstDerefV2 place ty with
        | true => rw [hz] at ha; injection ha
        | false =>
          rw [hz] at ha
          injection ha with ha
          subst ha
          exact match absPlace_ok hSup h h1 with
          | ⟨v, hv, _⟩ => by
            refine ⟨B, frame.locals, m, .inl rfl, ?_, h⟩
            unfold evalStatementV2
            dsimp only
            rw [hv]
            dsimp only
            rw [hz]
            rfl
  | assign dst rv =>
    exact match dst, ha with
    | ⟨k, []⟩, ha => by
      unfold tryStmt at ha
      dsimp only at ha
      induction hty : Trusted.MirSemantics.getElem? body.locals k with
      | none => rw [hty] at ha; injection ha
      | some ty =>
        rw [hty] at ha
        dsimp only at ha
        induction h1 : (match isConstRef ty rv with
          | true => some (constAV ty rv, st)
          | false => absRvalue body.locals st ty rv) with
        | none => rw [h1] at ha; injection ha
        | some r =>
          exact match r, h1 with
          | (a, st1), h1 => by
            rw [h1] at ha
            dsimp only at ha
            have hR : ∃ B', Grown W B B' ∧
                RvalOk W B' body.locals body.vtables frame.locals m ty rv a
                  st1 := by
              induction hC : isConstRef ty rv with
              | true =>
                rw [hC] at h1
                injection h1 with h1
                injection h1 with h2 h3
                subst h2
                subst h3
                exact isConstRef_ok h body.vtables hC
              | false =>
                rw [hC] at h1
                exact ⟨B, .inl rfl, absRvalue_ok hSup h h1⟩
            induction hz : noHazard body.locals st (some k) ty rv with
            | false => rw [hz] at ha; injection ha
            | true =>
              rw [hz] at ha
              exact match hR with
              | ⟨B', hG, v, ls1, m1, hE, hF, hAV⟩ => by
                exact match absStore_ok hF hty hAV ha with
                | ⟨ls2, m2, hW, hF2⟩ => by
                  refine ⟨B', ls2, m2, hG, ?_, hF2⟩
                  unfold evalStatementV2 placeStaticTyV2 resolvePlaceDestV2
                  dsimp only
                  rw [hty]
                  dsimp only
                  rw [hE]
                  dsimp only
                  rw [hW]
                  dsimp only
                  rw [noHazard_local h hty hz]
                  rfl
    | ⟨k, .deref :: rest⟩, ha => by
      have hS : StoreOk W B body.locals body.vtables frame.locals m
          ⟨k, .deref :: rest⟩ rv st' := by
        change (match absDerefStore body.locals st ⟨k, .deref :: rest⟩ rest
            rv with
          | some st' => some st'
          | none =>
            match absSliceStore body.locals st ⟨k, .deref :: rest⟩ rv with
            | some st' => some st'
            | none => absArrayStore body.locals st ⟨k, .deref :: rest⟩ rest
                rv) = some st' at ha
        induction h1 : absDerefStore body.locals st ⟨k, .deref :: rest⟩ rest
            rv with
        | some st1 =>
          rw [h1] at ha
          injection ha with ha
          subst ha
          exact absDerefStore_ok hSup h h1
        | none =>
          rw [h1] at ha
          dsimp only at ha
          induction h2 : absSliceStore body.locals st ⟨k, .deref :: rest⟩ rv with
          | some st1 =>
            rw [h2] at ha
            injection ha with ha
            subst ha
            exact absSliceStore_ok hSup h h2
          | none =>
            rw [h2] at ha
            exact absArrayStore_ok hSup h ha
      exact match hS with
      | ⟨dstTy, dest, v, ls1, m1, ls2, m2, h1, h2, h3, h4, h5, hF⟩ => by
        refine ⟨B, ls2, m2, .inl rfl, ?_, hF⟩
        unfold evalStatementV2
        dsimp only
        rw [h1]
        dsimp only
        rw [h2]
        dsimp only
        rw [h3]
        dsimp only
        rw [h4]
        dsimp only
        rw [h5]
        rfl
    | ⟨k, .field _ _ :: _⟩, ha | ⟨k, .index _ :: _⟩, ha
    | ⟨k, .constantIndex _ _ _ :: _⟩, ha | ⟨k, .subslice _ _ _ :: _⟩, ha
    | ⟨k, .downcast _ :: _⟩, ha | ⟨k, .unsupported :: _⟩, ha => by injection ha
  | _ => injection ha

/-- The frame after one statement. -/
@[expose] noncomputable def absStmt (tys : List MirTy) (st : List AS)
    (stmt : StatementKind) : Option (List AS) :=
  match tryStmt tys st stmt with
  | some st' => some st'
  | none => tryStmt tys (noTables st) stmt

/-- `absStmt` is sound. -/
theorem absStmt_ok {W : WriteSet} {B m : MemoryState} {body : Body}
    {frame : FrameState} {st st' : List AS} {stmt : StatementKind}
    (cm : CallerMemory) (hSup : LocalsSupported body.locals)
    (h : FrameOk W B body.locals st frame.locals m)
    (ha : absStmt body.locals st stmt = some st') :
    ∃ B' ls' m', Grown W B B' ∧ evalStatementV2 body frame m cm stmt =
        .step (afterStmt frame cm ls' m') ∧
      FrameOk W B' body.locals st' ls' m' := by
  unfold absStmt at ha
  induction h1 : tryStmt body.locals st stmt with
  | some st1 =>
    rw [h1] at ha
    injection ha with ha
    subst ha
    exact tryStmt_ok cm hSup h h1
  | none =>
    rw [h1] at ha
    exact tryStmt_ok cm hSup h.noTables ha

end Anneal.AutoV2
