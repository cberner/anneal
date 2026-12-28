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
public import Anneal.AutoV2.CoreSlice
public import Anneal.AutoV2.Write

public section

/-!
# Swapping two elements of a slice (`Anneal.AutoV2.CoreSwap`)

`<[T]>::swap` panics if an index is out of bounds. Otherwise it writes the
bytes of two integers through a `&mut` slice, like two assignments.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- Transfer of `<[T]>::swap` for integers. -/
@[expose] noncomputable def absSliceSwap (st : List AS) (elem : MirTy)
    (args : List (MirTy × AV)) (dstTy : MirTy) : Option CoreRes :=
  match asInt elem, args with
  | some (w, s), [(t1, a1), (t2, _), (t3, _)] =>
    if a1.isFree && MirTy.beq t1 (.ref .mut (.slice (.int w s))) &&
        (isUsize t2 && isUsize t3) && isUnitTy dstTy then
      some ⟨.any, st, true⟩
    else none
  | _, _ => none

section
variable {W : WriteSet} {B : MemoryState} {tys : List MirTy} {st : List AS}
  {ls : List LocalSlot} {m : MemoryState}

theorem ArgsOk.three {t1 t2 t3 : MirTy} {a1 a2 a3 : AV}
    {vs : List (MirTy × Val)}
    (h : ArgsOk W B tys ls [(t1, a1), (t2, a2), (t3, a3)] vs) :
    ∃ v1 v2 v3, vs = [(t1, v1), (t2, v2), (t3, v3)] ∧
      AVOk W B tys ls t1 a1 v1 ∧ AVOk W B tys ls t2 a2 v2 ∧
      AVOk W B tys ls t3 a3 v3 := by
  exact match vs, h with
  | [], h => by cases h
  | (t1', v1) :: vs, h => by
    exact match h with
    | ⟨h1, h2, h3⟩ => by
      subst h1
      exact match ArgsOk.two h3 with
      | ⟨v2, v3, hvs, h4, h5⟩ => by
        subst hvs
        exact ⟨v1, v2, v3, rfl, h2, h4, h5⟩

theorem intSize_beq (w : IntWidth) :
    Nat.beq (1 * (intLayout w).size) 0 = false := by
  cases w <;> rfl

/-- Reading and writing the bytes of an element of a slice. -/
theorem elem_bytes (h : FrameOk W B tys st ls m) {w : IntWidth} {p : PtrVal}
    {len : UInt64} (hS : SliceTo B W true w p len) {i : Nat}
    (hi : i < len.toNat) :
    (∃ bs, readBufBytesV2 m (intLayout w) p i 1 = .ok bs ∧
        bs.length = (intLayout w).size ∧ ∀ k, k < bs.length → InitAt bs k) ∧
      ∀ {bs : List AllocByte}, bs.length = (intLayout w).size →
        (∀ k, k < bs.length → InitAt bs k) →
        ∃ m', writeBufBytesV2 m (intLayout w) p i bs = .ok m' ∧
          FrameOk W B tys st ls m' := by
  exact match hS.elem hi false with
  | ⟨aid, hId, hP⟩ => by
    refine ⟨?_, fun {bs} hLen hInit => ?_⟩
    · exact match (hP.ext h.ext).int_bytes with
      | ⟨bs, hR, hLen, hInit⟩ => by
        refine ⟨bs, ?_, hLen, hInit⟩
        unfold readBufBytesV2
        rw [intSize_beq, hId, Nat.one_mul]
        exact hR
    · exact match h.write_bytes hP hLen hInit with
      | ⟨m', hW, hF⟩ => by
        refine ⟨m', ?_, hF⟩
        cases bs with
        | nil =>
          have hz : (0 : Nat) = (intLayout w).size := hLen
          have hb := intSize_beq w
          rw [← hz] at hb
          injection hb
        | cons b bs =>
          unfold writeBufBytesV2
          rw [hId]
          exact hW

/-- Swapping two elements of a slice panics, or keeps the frame. -/
theorem swap_run (h : FrameOk W B tys st ls m) {w : IntWidth} (s : Bool)
    {p : PtrVal} {len : UInt64} (hS : SliceTo B W true w p len)
    (a b : UInt64) : evalSliceSwapOutcome m (.int w s) p len a b = .panicked ∨
      ∃ m', evalSliceSwapOutcome m (.int w s) p len a b = .ok .unit m' ∧
        FrameOk W B tys st ls m' := by
  have hV := SliceTo.refValid (rm := .mut) s (hS.ext h.ext)
  unfold evalSliceSwapOutcome
  rw [hV, layout_int]
  dsimp only
  cases hG : (!Nat.blt a.toNat len.toNat || !Nat.blt b.toNat len.toNat) with
  | true => exact .inl rfl
  | false =>
    have hG := bool_or_eq_false hG
    have ha := (nat_blt_iff _ _).mp (bool_not_false_eq_true hG.1)
    have hb := (nat_blt_iff _ _).mp (bool_not_false_eq_true hG.2)
    exact match elem_bytes h hS ha, elem_bytes h hS hb with
    | ⟨⟨as, hRa, hLa, hIa⟩, hWa⟩, ⟨⟨bs, hRb, hLb, hIb⟩, _⟩ => by
      exact match hWa hLb hIb with
      | ⟨m1, hW1, hF1⟩ => by
        exact match (elem_bytes hF1 hS hb).2 hLa hIa with
        | ⟨m2, hW2, hF2⟩ => by
          refine .inr ⟨m2, ?_, hF2⟩
          rw [hRa, hRb]
          dsimp only
          rw [hW1]
          dsimp only
          rw [hW2]
          rfl

/-- `absSliceSwap` is sound. -/
theorem absSliceSwap_ok (h : FrameOk W B tys st ls m) {body : Body}
    {elem : MirTy} {args : List (MirTy × AV)} {vs : List (MirTy × Val)}
    {dstTy : MirTy} {r : CoreRes}
    (ha : absSliceSwap st elem args dstTy = some r)
    (hArgs : ArgsOk W B tys ls args vs) :
    CoreOk W B tys ls m body (.slice (.swap elem)) vs dstTy r := by
  unfold absSliceSwap at ha
  cases hE : asInt elem with
  | none => rw [hE] at ha; injection ha
  | some q =>
    exact match q, hE with
    | (w, s), hE => by
      rw [hE] at ha
      have hEl := asInt_eq hE
      subst hEl
      exact match args, ha, hArgs with
      | [], ha, _ => by injection ha
      | [_], ha, _ => by injection ha
      | [_, _], ha, _ => by injection ha
      | _ :: _ :: _ :: _ :: _, ha, _ => by injection ha
      | [(t1, a1), (t2, a2), (t3, a3)], ha, hArgs => by
        exact match hArgs.three with
        | ⟨v1, v2, v3, hvs, h1, h2, h3⟩ => by
          subst hvs
          dsimp only at ha
          cases hg : (a1.isFree &&
              MirTy.beq t1 (.ref .mut (.slice (.int w s))) &&
              (isUsize t2 && isUsize t3) && isUnitTy dstTy) with
          | false => rw [hg] at ha; injection ha
          | true =>
            rw [hg] at ha
            injection ha with ha
            subst ha
            have g1 := bool_and_left hg
            have g2 := bool_and_left g1
            have e1 := mirTy_beq_sound _ _ (bool_and_right g2)
            have e2 := isUsize_eq (bool_and_left (bool_and_right g1))
            have e3 := isUsize_eq (bool_and_right (bool_and_right g1))
            have e4 := isUnitTy_eq (bool_and_right hg)
            subst e1
            subst e2
            subst e3
            subst e4
            exact match (h1.free (bool_and_left g2)).slice_ptr,
                int_check_inv h2.check, int_check_inv h3.check with
            | ⟨p, len, hv, hS⟩, ⟨b2, hv2, _⟩, ⟨b3, hv3, _⟩ => by
              subst hv
              subst hv2
              subst hv3
              have hX : coreExec body m (.slice (.swap (.int w s)))
                  [(.ref .mut (.slice (.int w s)), .slicePtr p len),
                    (.int .isize false, .scalar ⟨.isize, false, b2⟩),
                    (.int .isize false, .scalar ⟨.isize, false, b3⟩)] .unit =
                  evalSliceSwapOutcome m (.int w s) p len
                    (UInt64.ofNat b2.toNat) (UInt64.ofNat b3.toNat) := by
                change (if !MirTy.beq (.int w s) (.int w s) then
                  CoreCallOutcome.fault .unsupported else _) = _
                rw [mirTy_beq_refl]
                rfl
              exact match swap_run h s hS (UInt64.ofNat b2.toNat)
                  (UInt64.ofNat b3.toNat) with
              | .inl hP => .inl ⟨rfl, hX.trans hP⟩
              | .inr ⟨m', hR, hF⟩ =>
                .inr ⟨.unit, m', hX.trans hR, hF, .plain rfl rfl⟩

end

end Anneal.AutoV2
