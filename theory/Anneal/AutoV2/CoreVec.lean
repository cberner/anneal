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
public import Anneal.AutoV2.Buffer
public import Anneal.AutoV2.Pointee
public import Anneal.AutoV2.Values
public import Anneal.AutoV2.Shape
public import Anneal.AutoV2.Frame
public import Anneal.AutoV2.CellRef
public import Anneal.AutoV2.Load
public import Anneal.AutoV2.Args
public import Anneal.AutoV2.Borrow
public import Anneal.AutoV2.Scalar
public import Anneal.AutoV2.CoreScalar
public import Anneal.AutoV2.VecAccess

public section

/-!
# Core calls on `Vec` and slice references (`Anneal.AutoV2.CoreVec`)

Transfer of `Vec::len`, `Vec` indexing and dereferencing, `<[T]>::len`, and
`<[T]>::is_empty`. Indexing may panic; every other operation returns.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- A reference to a `Vec` of integers. -/
@[expose] noncomputable def asVecRef (ty : MirTy) :
    Option (Mutability × IntWidth × Bool) :=
  match asRef ty with
  | some (mu, pt) =>
    match asIntVec pt with
    | some (w, s) => some (mu, w, s)
    | none => none
  | none => none

theorem asVecRef_eq {ty : MirTy} {mu : Mutability} {w : IntWidth} {s : Bool}
    (h : asVecRef ty = some (mu, w, s)) : ty = .ref mu (.vec (.int w s)) := by
  unfold asVecRef at h
  cases h1 : asRef ty with
  | none => rw [h1] at h; injection h
  | some p =>
    exact match p, h1 with
    | (mu', pt), h1 => by
      rw [h1] at h
      dsimp only at h
      cases h2 : asIntVec pt with
      | none => rw [h2] at h; injection h
      | some q =>
        exact match q, h2 with
        | (w', s'), h2 => by
          rw [h2] at h
          injection h with h
          injection h with e1 h
          injection h with e2 e3
          subst e1
          subst e2
          subst e3
          rw [asRef_eq h1, asIntVec_eq h2]

/-- The value came through a parameter or a load, not from a local. -/
@[expose] def AV.isAny : AV → Bool
  | .any => true
  | _ => false

/-- A mutability that a reborrow may ask for. -/
@[expose] noncomputable def mayReborrow (sm rm : Mutability) : Bool :=
  !(Mutability.beq sm .shared && Mutability.beq rm .mut)

/-- `Vec::index` or `Vec::index_mut`. -/
@[expose] def vecIndexOp : Mutability → CoreCallOp
  | .shared => .vecIndex
  | .mut => .vecIndexMut

/-- Transfer of `Vec` indexing that returns a `rm` reference. -/
@[expose] noncomputable def absVecIndex (st : List AS) (rm : Mutability)
    (args : List (MirTy × AV)) (dstTy : MirTy) : Option CoreRes :=
  match args with
  | [(t1, a1), (t2, _)] =>
    match asVecRef t1 with
    | some (mu, w, s) =>
      if a1.isAny && isUsize t2 && mayReborrow mu rm &&
          MirTy.beq dstTy (.ref rm (.int w s)) then
        some ⟨.any, st, true⟩
      else none
    | none => none
  | _ => none

/-- Transfer of `Vec::len`. -/
@[expose] noncomputable def absVecLen (st : List AS)
    (args : List (MirTy × AV)) (dstTy : MirTy) : Option CoreRes :=
  match args with
  | [(t1, a1)] =>
    match asVecRef t1 with
    | some _ =>
      if a1.isAny && isUsize dstTy then some ⟨.any, st, false⟩ else none
    | none => none
  | _ => none

/-- `Vec::deref`, or `Vec::deref_mut` if `rm` is `.mut`. -/
@[expose] def derefOp : Mutability → CoreCallOp
  | .shared => .vecDeref
  | .mut => .vecDerefMut

/-- Transfer of `derefOp rm`. -/
@[expose] noncomputable def absVecDeref (st : List AS) (rm : Mutability)
    (args : List (MirTy × AV)) (dstTy : MirTy) : Option CoreRes :=
  match args with
  | [(t1, a1)] =>
    match asVecRef t1 with
    | some (mu, w, s) =>
      if a1.isAny && (Mutability.beq rm .shared || Mutability.beq mu .mut) &&
          MirTy.beq dstTy (.ref rm (.slice (.int w s))) then
        some ⟨.any, st, false⟩
      else none
    | none => none
  | _ => none

/-- Transfer of `<[T]>::len`. -/
@[expose] noncomputable def absSliceLen (st : List AS)
    (args : List (MirTy × AV)) (dstTy : MirTy) : Option CoreRes :=
  match args with
  | [(t1, a1)] =>
    match asSliceRef t1 with
    | some _ =>
      if isUsize dstTy then
        match a1 with
        | .any => some ⟨.any, st, false⟩
        | .ownSlice k n =>
          match Trusted.MirSemantics.getElem? st k with
          | some (.cell _) => some ⟨.range n n, st, false⟩
          | _ => none
        | _ => none
      else none
    | none => none
  | _ => none

/-- Transfer of `<[T]>::is_empty`. -/
@[expose] noncomputable def absSliceIsEmpty (st : List AS) (elem : MirTy)
    (args : List (MirTy × AV)) (dstTy : MirTy) : Option CoreRes :=
  match args with
  | [(t1, a1)] =>
    match asSliceRef t1 with
    | some (_, w, s) =>
      if a1.isAny && MirTy.beq elem (.int w s) && MirTy.beq dstTy .bool then
        some ⟨.any, st, false⟩
      else none
    | none => none
  | _ => none

section
variable {W : WriteSet} {B : MemoryState} {tys : List MirTy} {st : List AS}
  {ls : List LocalSlot} {m : MemoryState}

theorem isAny_eq {a : AV} (h : a.isAny = true) : a = .any := by
  cases a <;> first | rfl | injection h

theorem ValOk.vec_ptr {mu : Mutability} {e : MirTy} {v : Val}
    (h : ValOk B W (.ref mu (.vec e)) v) :
    ∃ aid o, v = .ptr ⟨some aid, o, .isize⟩ ∧
      PointsTo B W (Mutability.beq mu .mut) (.vec e) aid o.toNat := by
  induction h.ref_inv with
  | inl hS =>
    exact match hS with
    | ⟨_, _, _, _, ht, _⟩ => by injection ht
  | inr hP =>
    exact match hP with
    | ⟨⟨_, o, w'⟩, aid, hv, hw, hId, hp⟩ => by
      dsimp only at hw hId hp
      subst hw
      subst hId
      exact ⟨aid, o, hv, hp⟩

theorem PointsTo.weakenMut {ty : MirTy} {mu : Bool} {aid : AllocId}
    {off : Nat} (rm : Bool) (hrm : rm = true → mu = true)
    (h : PointsTo m W mu ty aid off) : PointsTo m W rm ty aid off := by
  cases rm with
  | false => exact h.shared
  | true => rw [hrm rfl] at h; exact h

theorem mayReborrow_ok {sm rm : Mutability} (h : mayReborrow sm rm = true) :
    Mutability.beq rm .mut = true → Mutability.beq sm .mut = true := by
  cases sm with
  | «mut» => exact fun _ => rfl
  | shared =>
    cases rm with
    | shared => exact fun h => h
    | «mut» => injection h

theorem layout_int (w : IntWidth) (s : Bool) :
    layoutOfTyV2 (.int w s) = some (intLayout w) := rfl

/-- `evalVecIndexOutcome` panics or returns a valid reference. -/
theorem vecIndex_outcome (h : FrameOk W B tys st ls m) {mu rm : Mutability}
    {w : IntWidth} {s : Bool} {aid : AllocId} {o : UInt64} (idx : UInt64)
    (hmu : mayReborrow mu rm = true)
    (hp : PointsTo B W (Mutability.beq mu .mut) (.vec (.int w s)) aid
      o.toNat) :
    evalVecIndexOutcome m rm (.int w s) ⟨some aid, o, .isize⟩ idx = .panicked ∨
      ∃ v, evalVecIndexOutcome m rm (.int w s) ⟨some aid, o, .isize⟩ idx =
          .ok v m ∧ ValOk B W (.ref rm (.int w s)) v := by
  exact match hp.vecAt h.ext with
  | ⟨bp, cap, len, hv⟩ => by
    have hR := hv.read hp h.ext (Mutability.beq rm .mut) (mayReborrow_ok hmu)
    unfold evalVecIndexOutcome
    dsimp only
    rw [hR, layout_int]
    dsimp only
    cases hi : Nat.blt idx.toNat len.toNat with
    | false => exact .inl rfl
    | true =>
      refine .inr ?_
      exact match hv.elem h.ext ((nat_blt_iff _ _).mp hi) with
      | ⟨b, oo, hAdv, hE⟩ => by
        have hE' := hE.weakenMut (Mutability.beq rm .mut) (mayReborrow_ok hmu)
        rw [hAdv]
        have hV := PointsTo.refValid (rm := rm) .isize (hE'.ext h.ext)
        change ∃ v, (match refValidInMem m rm (.int w s)
            (.ptr ⟨some b, oo, .isize⟩) with
          | .error k => CoreCallOutcome.fault k
          | .ok () => .ok (.ptr ⟨some b, oo, .isize⟩) m) = _ ∧ _
        rw [hV]
        exact ⟨_, rfl, ValOk.thin hE'⟩

theorem vecIndex_exec (body : Body) {mu rm : Mutability} (w : IntWidth)
    (s : Bool) (p : PtrVal) (sv : ScalarVal)
    (hmu : mayReborrow mu rm = true) :
    coreExec body m (vecIndexOp rm)
        [(.ref mu (.vec (.int w s)), .ptr p), (.int .isize false, .scalar sv)]
        (.ref rm (.int w s)) =
      evalVecIndexOutcome m rm (.int w s) p (UInt64.ofNat sv.bits.toNat) := by
  have hE : ∀ (b : Bool) (x : CoreCallOutcome) (y : CoreCallOutcome),
      b = true → (match (if !b then
          some (CoreCallOutcome.fault .unsupported) else some x) with
        | some res => res
        | none => y) = x := by
    intro b x y hb
    subst hb
    rfl
  cases rm with
  | shared => exact hE _ _ _ (mirTy_beq_refl _)
  | «mut» =>
    cases mu with
    | shared => injection hmu
    | «mut» => exact hE _ _ _ (mirTy_beq_refl _)

/-- `absVecIndex` is sound. -/
theorem absVecIndex_ok (h : FrameOk W B tys st ls m) {body : Body}
    {rm : Mutability} {args : List (MirTy × AV)} {vs : List (MirTy × Val)}
    {dstTy : MirTy} {r : CoreRes}
    (ha : absVecIndex st rm args dstTy = some r)
    (hArgs : ArgsOk W B tys ls args vs) :
    CoreOk W B tys ls m body (vecIndexOp rm) vs dstTy r := by
  exact match args, ha, hArgs with
  | [], ha, _ => by injection ha
  | [_], ha, _ => by injection ha
  | _ :: _ :: _ :: _, ha, _ => by injection ha
  | [(t1, a1), (t2, a2)], ha, hArgs => by
    exact match hArgs.two with
    | ⟨v1, v2, hvs, h1, h2⟩ => by
      subst hvs
      unfold absVecIndex at ha
      dsimp only at ha
      cases ht : asVecRef t1 with
      | none => rw [ht] at ha; injection ha
      | some q =>
        exact match q, ht with
        | (mu, w, s), ht => by
          rw [ht] at ha
          dsimp only at ha
          cases hg : (a1.isAny && isUsize t2 && mayReborrow mu rm &&
              MirTy.beq dstTy (.ref rm (.int w s))) with
          | false => rw [hg] at ha; injection ha
          | true =>
            rw [hg] at ha
            injection ha with ha
            subst ha
            have g2 := bool_and_left hg
            have g1 := bool_and_left g2
            have e1 := asVecRef_eq ht
            have e2 := isUsize_eq (bool_and_right g1)
            have hBeq := bool_and_right hg
            have e3 := mirTy_beq_sound _ _ hBeq
            subst e1
            subst e2
            subst e3
            have hAny := isAny_eq (bool_and_left g1)
            subst hAny
            exact match ValOk.vec_ptr h1, int_check_inv h2.check with
            | ⟨aid, o, hv1, hp⟩, ⟨b2, hv2, _⟩ => by
              subst hv1
              subst hv2
              have hO := vecIndex_outcome h (UInt64.ofNat b2.toNat)
                (bool_and_right g2) hp
              have hE := vecIndex_exec (m := m) body w s ⟨some aid, o, .isize⟩
                ⟨.isize, false, b2⟩ (bool_and_right g2)
              induction hO with
              | inl hP => exact .inl ⟨rfl, hE.trans hP⟩
              | inr hR =>
                exact match hR with
                | ⟨v, hv, hOk⟩ => by exact .inr ⟨v, m, hE.trans hv, h, hOk⟩

/-- `absVecLen` is sound. -/
theorem absVecLen_ok (h : FrameOk W B tys st ls m) {body : Body}
    {args : List (MirTy × AV)} {vs : List (MirTy × Val)}
    {dstTy : MirTy} {r : CoreRes} (ha : absVecLen st args dstTy = some r)
    (hArgs : ArgsOk W B tys ls args vs) :
    CoreOk W B tys ls m body .vecLen vs dstTy r := by
  exact match args, ha, hArgs with
  | [], ha, _ => by injection ha
  | _ :: _ :: _, ha, _ => by injection ha
  | [(t1, a1)], ha, hArgs => by
    exact match hArgs.one with
    | ⟨v1, hvs, h1⟩ => by
      subst hvs
      unfold absVecLen at ha
      dsimp only at ha
      cases ht : asVecRef t1 with
      | none => rw [ht] at ha; injection ha
      | some q =>
        exact match q, ht with
        | (mu, w, s), ht => by
          rw [ht] at ha
          dsimp only at ha
          cases hg : (a1.isAny && isUsize dstTy) with
          | false => rw [hg] at ha; injection ha
          | true =>
            rw [hg] at ha
            injection ha with ha
            subst ha
            have e1 := asVecRef_eq ht
            have e2 := isUsize_eq (bool_and_right hg)
            subst e1
            subst e2
            have hAny := isAny_eq (bool_and_left hg)
            subst hAny
            exact match ValOk.vec_ptr h1 with
            | ⟨aid, o, hv1, hp⟩ => by
              subst hv1
              exact match hp.vecAt h.ext with
              | ⟨bp, cap, len, hv⟩ => by
                have hR := hv.read hp h.ext false (fun h => by injection h)
                refine .inr ⟨usizeScalarVal len.toNat, m, ?_, h,
                  valOk_of_copyData B W rfl (check_trunc .isize false _)⟩
                change CoreCallOutcome.ofExcept
                  (match evalVecLen m (.int w s) ⟨some aid, o, .isize⟩ with
                  | .error k => .error k
                  | .ok v => .ok (v, m)) = _
                unfold evalVecLen
                rw [hR]
                rfl

/-- A slice reference that `sliceFromRawPartsCheck` accepts. -/
theorem ValOk.slice {mu : Mutability} {w : IntWidth} {s : Bool} {p : PtrVal}
    {len : UInt64} (h : SliceTo B W (Mutability.beq mu .mut) w p len) :
    ValOk B W (.ref mu (.slice (.int w s))) (.slicePtr p len) :=
  .ref ⟨w, s, rfl, h⟩

/-- An operation of `Vec` that never panics. -/
theorem alloc_exec (b : Bool) (x : Except FaultKind (Val × MemoryState))
    (y : CoreCallOutcome) (hb : b = true) :
    (match (match (if !b then some (Except.error FaultKind.unsupported)
        else some x) with
      | some res => some (CoreCallOutcome.ofExcept res)
      | none => none) with
    | some res => res
    | none => y) = CoreCallOutcome.ofExcept x := by
  subst hb
  rfl

/-- `absVecDeref` is sound. -/
theorem absVecDeref_ok (h : FrameOk W B tys st ls m) {body : Body}
    {rm : Mutability} {args : List (MirTy × AV)} {vs : List (MirTy × Val)}
    {dstTy : MirTy} {r : CoreRes} (ha : absVecDeref st rm args dstTy = some r)
    (hArgs : ArgsOk W B tys ls args vs) :
    CoreOk W B tys ls m body (derefOp rm) vs dstTy r := by
  exact match args, ha, hArgs with
  | [], ha, _ => by injection ha
  | _ :: _ :: _, ha, _ => by injection ha
  | [(t1, a1)], ha, hArgs => by
    exact match hArgs.one with
    | ⟨v1, hvs, h1⟩ => by
      subst hvs
      unfold absVecDeref at ha
      dsimp only at ha
      cases ht : asVecRef t1 with
      | none => rw [ht] at ha; injection ha
      | some q =>
        exact match q, ht with
        | (mu, w, s), ht => by
          rw [ht] at ha
          dsimp only at ha
          cases hg : (a1.isAny &&
              (Mutability.beq rm .shared || Mutability.beq mu .mut) &&
              MirTy.beq dstTy (.ref rm (.slice (.int w s)))) with
          | false => rw [hg] at ha; injection ha
          | true =>
            rw [hg] at ha
            injection ha with ha
            subst ha
            have e1 := asVecRef_eq ht
            have e2 := mirTy_beq_sound _ _ (bool_and_right hg)
            subst e1
            subst e2
            have hAny := isAny_eq (bool_and_left (bool_and_left hg))
            subst hAny
            have hMu : Mutability.beq rm .mut = true →
                Mutability.beq mu .mut = true := by
              have hG := bool_and_right (bool_and_left hg)
              cases rm with
              | shared => exact fun hc => by injection hc
              | «mut» => exact fun _ => hG
            exact match ValOk.vec_ptr h1 with
            | ⟨aid, o, hv1, hp⟩ => by
              subst hv1
              exact match hp.vecAt h.ext with
              | ⟨bp, cap, len, hv⟩ => by
                have hR := hv.read hp h.ext (Mutability.beq rm .mut) hMu
                have hS : SliceTo B W (Mutability.beq rm .mut) w bp len := by
                  have hS := hv.slice
                  cases hr : Mutability.beq rm .mut with
                  | true => rw [hMu hr] at hS; exact hS
                  | false =>
                    cases hm : Mutability.beq mu .mut with
                    | false => rw [hm] at hS; exact hS
                    | true => rw [hm] at hS; exact hS.shared
                have hV := SliceTo.refValid (rm := rm) s (hS.ext h.ext)
                refine .inr ⟨.slicePtr bp len, m, ?_, h, .ref ⟨w, s, rfl, hS⟩⟩
                have hE : evalVecDeref m rm (.int w s)
                    ⟨some aid, o, .isize⟩ = .ok (.slicePtr bp len) := by
                  unfold evalVecDeref
                  dsimp only
                  rw [hR]
                  dsimp only
                  rw [hV]
                cases rm with
                | shared =>
                  refine (alloc_exec _ _ _ (mirTy_beq_refl _)).trans ?_
                  rw [hE]
                  rfl
                | «mut» =>
                  cases mu with
                  | shared => injection hMu rfl
                  | «mut» =>
                    refine (alloc_exec _ _ _ (mirTy_beq_refl _)).trans ?_
                    rw [hE]
                    rfl

theorem ValOk.slice_ptr {mu : Mutability} {w : IntWidth} {s : Bool} {v : Val}
    (h : ValOk B W (.ref mu (.slice (.int w s))) v) :
    ∃ p len, v = .slicePtr p len ∧
      SliceTo B W (Mutability.beq mu .mut) w p len := by
  induction h.ref_inv with
  | inl hS =>
    exact match hS with
    | ⟨w', s', p, len, ht, hv, hSl⟩ => by
      injection ht with ht
      injection ht with e1 e2
      subst e1
      subst e2
      exact ⟨p, len, hv, hSl⟩
  | inr hP =>
    exact match hP with
    | ⟨p, aid, _, _, _, hPt⟩ => by
      exact match hPt.supported with
      | ⟨_, _, hpl⟩ => by injection hpl

theorem sliceLen_exec {body : Body} {mu : Mutability} {w : IntWidth}
    {s : Bool} {p : PtrVal} {len : UInt64}
    (hV : refValidInMem m mu (.slice (.int w s)) (.slicePtr p len) = .ok ()) :
    coreExec body m .sliceLen [(.ref mu (.slice (.int w s)), .slicePtr p len)]
      (.int .isize false) =
      .ok (.scalar ⟨.isize, false, truncateBits .isize
        (BitVec.ofNat 128 len.toNat)⟩) m := by
  change (match (match refValidInMem m mu (.slice (.int w s))
      (.slicePtr p len) with
    | .error k => Except.error k
    | .ok () => Except.ok (Val.scalar ⟨.isize, false,
        truncateBits .isize (BitVec.ofNat 128 len.toNat)⟩)) with
    | .ok v => CoreCallOutcome.ok v m
    | .error k => .fault k) = _
  rw [hV]

/-- `absSliceLen` is sound. -/
theorem absSliceLen_ok (h : FrameOk W B tys st ls m) {body : Body}
    {args : List (MirTy × AV)} {vs : List (MirTy × Val)}
    {dstTy : MirTy} {r : CoreRes} (ha : absSliceLen st args dstTy = some r)
    (hArgs : ArgsOk W B tys ls args vs) :
    CoreOk W B tys ls m body .sliceLen vs dstTy r := by
  exact match args, ha, hArgs with
  | [], ha, _ => by injection ha
  | _ :: _ :: _, ha, _ => by injection ha
  | [(t1, a1)], ha, hArgs => by
    exact match hArgs.one with
    | ⟨v1, hvs, h1⟩ => by
      subst hvs
      unfold absSliceLen at ha
      dsimp only at ha
      cases ht : asSliceRef t1 with
      | none => rw [ht] at ha; injection ha
      | some q =>
        exact match q, ht with
        | (mu, w, s), ht => by
          rw [ht] at ha
          dsimp only at ha
          cases hg : isUsize dstTy with
          | false => rw [hg] at ha; injection ha
          | true =>
            rw [hg] at ha
            have e1 := asSliceRef_eq ht
            have e2 := isUsize_eq hg
            subst e1
            subst e2
            cases a1 with
            | any =>
              injection ha with ha
              subst ha
              exact match ValOk.slice_ptr h1 with
              | ⟨p, len, hv1, hS⟩ => by
                subst hv1
                exact .inr ⟨_, m, sliceLen_exec
                  (SliceTo.refValid (rm := mu) s (hS.ext h.ext)), h,
                  valOk_of_copyData B W rfl (check_trunc .isize false _)⟩
            | ownSlice k n =>
              dsimp only at ha
              exact match h1 with
              | ⟨mu0, e, aid, hT, hB, hty, hl, hv⟩ => by
                injection hT with e1 e2
                injection e2 with e2
                subst e1
                subst e2
                subst hv
                cases hst : Trusted.MirSemantics.getElem? st k with
                | none => rw [hst] at ha; injection ha
                | some sk =>
                  rw [hst] at ha
                  cases sk with
                  | cell c =>
                    injection ha with ha
                    subst ha
                    exact match h.slot hty hst with
                    | ⟨sl, hl', hOk⟩ => by
                      exact match cell_sliceTo (mu := Mutability.beq mu .mut)
                          (W' := fun _ _ => True) (fun _ _ _ => True.intro)
                          hB hOk with
                      | ⟨hLt, aid', hsl, hS⟩ => by
                        subst hsl
                        rw [hl] at hl'
                        injection hl' with hl'
                        injection hl' with hl'
                        injection hl' with hl' _
                        subst hl'
                        have hN : (UInt64.ofNat n).toNat = n :=
                          Nat.mod_eq_of_lt hLt
                        have hBits : (truncateBits .isize (BitVec.ofNat 128
                            (UInt64.ofNat n).toNat)).toNat = n := by
                          rw [hN,
                            truncateBits_ofNat_of_lt .isize hLt]
                          exact Nat.mod_eq_of_lt
                            (Nat.lt_trans hLt (by decide))
                        exact .inr ⟨_, m, sliceLen_exec (hS.refValid s), h,
                          .isize, _, rfl, rfl, check_trunc .isize false _,
                          Nat.le_of_eq hBits.symm, Nat.le_of_eq hBits⟩
                  | _ => injection ha
            | _ => injection ha

/-- `absSliceIsEmpty` is sound. -/
theorem absSliceIsEmpty_ok (h : FrameOk W B tys st ls m) {body : Body}
    {elem : MirTy} {args : List (MirTy × AV)} {vs : List (MirTy × Val)}
    {dstTy : MirTy} {r : CoreRes}
    (ha : absSliceIsEmpty st elem args dstTy = some r)
    (hArgs : ArgsOk W B tys ls args vs) :
    CoreOk W B tys ls m body (.sliceIsEmpty elem) vs dstTy r := by
  exact match args, ha, hArgs with
  | [], ha, _ => by injection ha
  | _ :: _ :: _, ha, _ => by injection ha
  | [(t1, a1)], ha, hArgs => by
    exact match hArgs.one with
    | ⟨v1, hvs, h1⟩ => by
      subst hvs
      unfold absSliceIsEmpty at ha
      dsimp only at ha
      cases ht : asSliceRef t1 with
      | none => rw [ht] at ha; injection ha
      | some q =>
        exact match q, ht with
        | (mu, w, s), ht => by
          rw [ht] at ha
          dsimp only at ha
          cases hg : (a1.isAny && MirTy.beq elem (.int w s) &&
              MirTy.beq dstTy .bool) with
          | false => rw [hg] at ha; injection ha
          | true =>
            rw [hg] at ha
            injection ha with ha
            subst ha
            have g1 := bool_and_left hg
            have e1 := asSliceRef_eq ht
            have e2 := mirTy_beq_sound _ _ (bool_and_right g1)
            have e3 := mirTy_beq_sound _ _ (bool_and_right hg)
            subst e1
            subst e2
            subst e3
            have hAny := isAny_eq (bool_and_left g1)
            subst hAny
            exact match ValOk.slice_ptr h1 with
            | ⟨p, len, hv1, hS⟩ => by
              subst hv1
              have hV := SliceTo.refValid (rm := mu) s (hS.ext h.ext)
              have hE : coreExec body m (.sliceIsEmpty (.int w s))
                  [(.ref mu (.slice (.int w s)), .slicePtr p len)] .bool =
                  CoreCallOutcome.ofExcept
                    (match refValidInMem m mu (.slice (.int w s))
                        (.slicePtr p len) with
                    | .error k => .error k
                    | .ok () => .ok (.bool (Nat.beq len.toNat 0), m)) := by
                cases w <;> cases s <;> rfl
              rw [hV] at hE
              exact .inr ⟨_, m, hE, h, .plain rfl rfl⟩

end

end Anneal.AutoV2
