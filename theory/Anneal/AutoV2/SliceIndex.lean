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
public import Anneal.AutoV2.Lists
public import Anneal.AutoV2.Memory
public import Anneal.AutoV2.Values
public import Anneal.AutoV2.Shape
public import Anneal.AutoV2.Frame
public import Anneal.AutoV2.Args
public import Anneal.AutoV2.Borrow
public import Anneal.AutoV2.ScalarRvalue

public section

/-!
# Lengths of slices (`Anneal.AutoV2.SliceIndex`)

`rustc` checks an index into a slice `*r` by comparing it with
`PtrMetadata(r)`. For a `&mut` it first makes a raw pointer with
`&raw const (fake) *r`, which serves no other purpose. `absMeta` and `absFake`
record how these values depend on `r`.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- Description of the length of the slice behind the pointer `opnd`, and the
frame after it. -/
@[expose] noncomputable def absMeta (tys : List MirTy) (st : List AS)
    (dstTy : MirTy) (opnd : Operand) : Option (AV × List AS) :=
  match isUsize dstTy, absOperand tys st opnd with
  | true, some (ty, a, st1) =>
    match a with
    | .rel (.raw k) => some (.rel (.len k), st1)
    | .any =>
      match asSliceRef ty, copiedLocal opnd with
      | some _, some k =>
        if isValSlot st k then some (.rel (.len k), st1) else some (.any, st1)
      | some _, none => some (.any, st1)
      | none, _ => none
    | _ => none
  | _, _ => none

/-- Description of `&raw const (fake) *k`. -/
@[expose] noncomputable def absFake (tys : List MirTy) (st : List AS)
    (dstTy : MirTy) (place : Place) : Option (AV × List AS) :=
  match place.projection, Trusted.MirSemantics.getElem? tys place.localId,
      Trusted.MirSemantics.getElem? st place.localId with
  | [.deref], some ty, some (.val .any) =>
    match asSliceRef ty with
    | some (_, w, s) =>
      if MirTy.beq dstTy (.rawPtr .shared (.slice (.int w s))) then
        some (.rel (.raw place.localId), st)
      else none
    | none => none
  | _, _, _ => none

section
variable {W : WriteSet} {B : MemoryState} {tys : List MirTy} {st : List AS}
  {ls : List LocalSlot} {m : MemoryState}

/-- The length as a `usize`. -/
theorem lenBits_ok (len : UInt64) :
    (truncateBits .isize (BitVec.ofNat 128 len.toNat)).toNat = len.toNat ∧
      checkValV2 (.scalar ⟨.isize, false,
        truncateBits .isize (BitVec.ofNat 128 len.toNat)⟩)
        (.int .isize false) = true := by
  have hLt : len.toNat < Nat.pow 2 64 := len.toBitVec.isLt
  refine ⟨?_, check_trunc .isize false _⟩
  rw [truncateBits_ofNat_of_lt .isize hLt]
  exact Nat.mod_eq_of_lt (Nat.lt_trans hLt (by decide))

/-- `absMeta` is sound. -/
theorem absMeta_ok (hSup : LocalsSupported tys)
    (h : FrameOk W B tys st ls m) {vt : List VTableDesc} {opnd : Operand}
    {dstTy : MirTy} {a : AV} {st' : List AS}
    (ha : absMeta tys st dstTy opnd = some (a, st')) :
    RvalOk W B tys vt ls m dstTy (.unaryOp .ptrMetadata opnd) a st' := by
  unfold absMeta at ha
  cases hu : isUsize dstTy with
  | false => rw [hu] at ha; injection ha
  | true =>
    cases h1 : absOperand tys st opnd with
    | none => rw [hu, h1] at ha; injection ha
    | some r =>
      exact match r, h1 with
      | (ty, b, st1), h1 => by
        rw [hu, h1] at ha
        dsimp only at ha
        have hT := isUsize_eq hu
        subst hT
        exact match absOperand_ok hSup h h1 with
        | ⟨v, ls1, hE, hF, hAV, _⟩ => by
          have hRef : ∀ {mu : Mutability} {w : IntWidth} {s : Bool}
              {p : PtrVal} {len : UInt64}, ty = .ref mu (.slice (.int w s)) →
              v = .slicePtr p len →
              refValidInMem m mu (.slice (.int w s)) (.slicePtr p len) =
                .ok () →
              evalRvalueV2 tys ls m (.int .isize false)
                (.unaryOp .ptrMetadata opnd) vt =
                .ok (.scalar ⟨.isize, false, truncateBits .isize
                  (BitVec.ofNat 128 len.toNat)⟩, ls1, m) := by
            intro mu w s p len ht hv hR
            subst ht
            subst hv
            change (match evalOperandToSlotV2 tys ls m opnd with
              | .error k => Except.error k
              | .ok (_, none, _, _) => Except.error FaultKind.undefined
              | .ok (srcTy, some val, locals1, mem1) => _) = _
            rw [hE]
            dsimp only
            rw [mirTy_beq_refl, hR]
            rfl
          cases b with
          | any =>
            dsimp only at ha
            cases hr : asSliceRef ty with
            | none => rw [hr] at ha; injection ha
            | some q =>
              exact match q, hr with
              | (mu, w, s), hr => by
                rw [hr] at ha
                have ht := asSliceRef_eq hr
                subst ht
                have hV : ValOk B W (.ref mu (.slice (.int w s))) v := hAV
                induction hV.ref_inv with
                | inr hP =>
                  exact match hP with
                  | ⟨p, aid, hv, _, _, hPt⟩ => by
                    exact match hPt.supported with
                    | ⟨_, _, hpl⟩ => by
                      injection pointeeLeaves_shape hpl
                | inl hS =>
                  exact match hS with
                  | ⟨w', s', p, len, he, hv, hSl⟩ => by
                    injection he with he
                    injection he with e1 e2
                    subst e1
                    subst e2
                    subst hv
                    have hEval := hRef rfl rfl
                      ((hSl.ext h.ext).refValid (rm := mu) s)
                    have hAny : AVOk W B tys ls1 (.int .isize false) .any
                        (.scalar ⟨.isize, false, truncateBits .isize
                          (BitVec.ofNat 128 len.toNat)⟩) :=
                      .plain rfl (lenBits_ok len).2
                    cases hc : copiedLocal opnd with
                    | none =>
                      rw [hc] at ha
                      injection ha with ha
                      injection ha with h2 h3
                      subst h2
                      subst h3
                      exact ⟨_, ls1, m, hEval, hF, hAny⟩
                    | some k =>
                      rw [hc] at ha
                      dsimp only at ha
                      cases hvs : isValSlot st k with
                      | false =>
                        rw [hvs] at ha
                        injection ha with ha
                        injection ha with h2 h3
                        subst h2
                        subst h3
                        exact ⟨_, ls1, m, hEval, hF, hAny⟩
                      | true =>
                        rw [hvs] at ha
                        injection ha with ha
                        injection ha with h2 h3
                        subst h2
                        subst h3
                        rw [copiedLocal_inv hc] at hE
                        exact match copy_local_inv hSup h hvs hE with
                        | ⟨hk1, hk2, hk3⟩ => by
                          subst hk3
                          exact ⟨_, _, m, hEval, hF, _, rfl, rfl,
                            (lenBits_ok len).2, mu, w, s, p, len, hk1, hk2,
                            (lenBits_ok len).1.symm⟩
          | rel r =>
            cases r with
            | raw k =>
              injection ha with ha
              injection ha with h2 h3
              subst h2
              subst h3
              exact match hAV with
              | ⟨mu, w, s, p, len, ht, hv, _, hk1, hk2⟩ => by
                subst ht
                subst hv
                refine ⟨.scalar ⟨.isize, false, truncateBits .isize
                    (BitVec.ofNat 128 len.toNat)⟩, ls1, m, ?_, hF, _, rfl, rfl,
                  (lenBits_ok len).2, mu, w, s, p, len, hk1, hk2,
                  (lenBits_ok len).1.symm⟩
                change (match evalOperandToSlotV2 tys ls m opnd with
                  | .error k => Except.error k
                  | .ok (_, none, _, _) => Except.error FaultKind.undefined
                  | .ok (srcTy, some val, locals1, mem1) => _) = _
                rw [hE]
                dsimp only
                rw [mirTy_beq_refl]
                rfl
            | _ => injection ha
          | _ => injection ha

/-- `absFake` is sound. -/
theorem absFake_ok (h : FrameOk W B tys st ls m) {vt : List VTableDesc}
    {place : Place} {dstTy : MirTy} {a : AV} {st' : List AS}
    (ha : absFake tys st dstTy place = some (a, st')) :
    RvalOk W B tys vt ls m dstTy (.fakeAddressOf place) a st' := by
  exact match place, ha with
  | ⟨k, []⟩, ha => by injection ha
  | ⟨k, .field _ _ :: _⟩, ha => by injection ha
  | ⟨k, .index _ :: _⟩, ha => by injection ha
  | ⟨k, .constantIndex _ _ _ :: _⟩, ha => by injection ha
  | ⟨k, .subslice _ _ _ :: _⟩, ha => by injection ha
  | ⟨k, .downcast _ :: _⟩, ha => by injection ha
  | ⟨k, .unsupported :: _⟩, ha => by injection ha
  | ⟨k, .deref :: _ :: _⟩, ha => by injection ha
  | ⟨k, [.deref]⟩, ha => by
    unfold absFake at ha
    dsimp only at ha
    cases hty : Trusted.MirSemantics.getElem? tys k with
    | none => rw [hty] at ha; injection ha
    | some ty =>
      cases hst : Trusted.MirSemantics.getElem? st k with
      | none => rw [hty, hst] at ha; injection ha
      | some s =>
        rw [hty, hst] at ha
        cases s with
        | val b =>
          cases b with
          | any =>
            dsimp only at ha
            cases hr : asSliceRef ty with
            | none => rw [hr] at ha; injection ha
            | some q =>
              exact match q, hr, h.slot hty hst with
              | (mu, w, s), hr, ⟨sl, hl, v, hsl, hAV⟩ => by
                rw [hr] at ha
                dsimp only at ha
                have ht := asSliceRef_eq hr
                subst ht
                subst hsl
                cases hb : MirTy.beq dstTy
                    (.rawPtr .shared (.slice (.int w s))) with
                | false => rw [hb] at ha; injection ha
                | true =>
                  rw [hb] at ha
                  injection ha with ha
                  injection ha with h2 h3
                  subst h2
                  subst h3
                  have hD := mirTy_beq_sound _ _ hb
                  subst hD
                  have hV : ValOk B W (.ref mu (.slice (.int w s))) v := hAV
                  induction hV.ref_inv with
                  | inr hP =>
                    exact match hP with
                    | ⟨_, _, _, _, _, hPt⟩ => by
                      exact match hPt.supported with
                      | ⟨_, _, hpl⟩ => by injection pointeeLeaves_shape hpl
                  | inl hS =>
                    exact match hS with
                    | ⟨w', s', p, len, he, hv, hSl⟩ => by
                      injection he with he
                      injection he with e1 e2
                      subst e1
                      subst e2
                      subst hv
                      have hR := (hSl.ext h.ext).refValid (rm := mu) s
                      refine ⟨.slicePtr p len, ls, m, ?_, h, mu, w, s, p, len,
                        rfl, rfl, ?_, hty, hl⟩
                      · change evalFakeAddressOfRvalueV2 tys ls m _
                          ⟨k, [.deref]⟩ vt = _
                        unfold evalFakeAddressOfRvalueV2
                        dsimp only
                        rw [hty, hl]
                        dsimp only
                        rw [mirTy_beq_refl]
                        change (match refValidInMemWithVTables vt m mu
                            (.slice (.int w s)) (.slicePtr p len) with
                          | .error k => Except.error k
                          | .ok () => Except.ok (Val.slicePtr p len, ls, m)) = _
                        rw [refValid_vtables rfl, hR]
                      · have hWd := hSl.1
                        change (IntWidth.beq p.width .isize) = true
                        rw [hWd]
                        rfl
          | _ => injection ha
        | _ => injection ha

end

end Anneal.AutoV2
