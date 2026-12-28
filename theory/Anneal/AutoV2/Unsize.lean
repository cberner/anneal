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
public import Anneal.AutoV2.Pointee
public import Anneal.AutoV2.Values
public import Anneal.AutoV2.Shape
public import Anneal.AutoV2.Cell
public import Anneal.AutoV2.Frame
public import Anneal.AutoV2.CellRef
public import Anneal.AutoV2.Operand
public import Anneal.AutoV2.Args
public import Anneal.AutoV2.Borrow

public section

/-!
# References to arrays as slices (`Anneal.AutoV2.Unsize`)

`&[T; N]` coerces to `&[T]`, both for a reference that the caller passed and
for a reference to a local array.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- Description of the slice reference for a reference to an array of `n`
elements. -/
@[expose] noncomputable def unsizeAV (st : List AS) (n : Nat) :
    AV → Option AV
  | .any => some .any
  | .table lo hi k => some (.table lo hi k)
  | .own k =>
    match Trusted.MirSemantics.getElem? st k with
    | some (.cell _) => some (.ownSlice k n)
    | _ => none
  | _ => none

/-- Transfer of the coercion from a reference to an array to a reference to a
slice. -/
@[expose] noncomputable def absUnsize (tys : List MirTy) (st : List AS)
    (opnd : Operand) (castTy : MirTy) : Option (AV × List AS) :=
  match absOperand tys st opnd with
  | none => none
  | some (ty, a, st1) =>
    match asRef ty, asSliceRef castTy with
    | some (mu, pt), some (mu', w', s') =>
      match asIntArray pt with
      | some (w, s, n) =>
        if IntWidth.beq w w' && (s == s') &&
            !(Mutability.beq mu .shared && Mutability.beq mu' .mut) &&
            Nat.blt (n * (intLayout w).size) isizeMaxBytes then
          match unsizeAV st1 n a with
          | some a' => some (a', st1)
          | none => none
        else none
      | none => none
    | _, _ => none

section
variable {W : WriteSet} {B : MemoryState} {tys : List MirTy} {st : List AS}
  {ls : List LocalSlot} {m : MemoryState}

/-- The semantics of the coercion, given that both references are valid. -/
theorem unsize_eval {vt : List VTableDesc} {opnd : Operand}
    {mu mu' : Mutability} {w : IntWidth} {s : Bool} {n : Nat} {p : PtrVal}
    {ls1 : List LocalSlot}
    (he : evalOperandToSlotV2 tys ls m opnd =
      .ok (.ref mu (.array (.int w s) n), some (.ptr p), ls1, m))
    (hMu : (Mutability.beq mu .shared && Mutability.beq mu' .mut) = false)
    (hN : n < Nat.pow 2 64)
    (h1 : refValidInMem m mu (.array (.int w s) n) (.ptr p) = .ok ())
    (h2 : refValidInMem m mu' (.slice (.int w s))
      (.slicePtr p (UInt64.ofNat n)) = .ok ()) :
    evalRvalueV2 tys ls m (.ref mu' (.slice (.int w s)))
      (.cast .unsize opnd (.ref mu' (.slice (.int w s)))) vt =
      .ok (.slicePtr p (UInt64.ofNat n), ls1, m) := by
  unfold evalRvalueV2
  dsimp only
  rw [mirTy_beq_refl, he]
  dsimp only
  rw [mirTy_beq_refl, nat_blt_true hN, hMu, h1]
  dsimp only
  rw [h2]
  rfl

/-- Coercion of a reference that the frame did not take. -/
theorem unsize_ref (h : FrameOk W B tys st ls m) {vt : List VTableDesc}
    {opnd : Operand} {mu mu' : Mutability} {w : IntWidth} {s : Bool} {n : Nat}
    {v : Val} {ls1 : List LocalSlot}
    (he : evalOperandToSlotV2 tys ls m opnd =
      .ok (.ref mu (.array (.int w s) n), some v, ls1, m))
    (hMu : (Mutability.beq mu .shared && Mutability.beq mu' .mut) = false)
    (hLt : n < Nat.pow 2 64) (hSz : n * (intLayout w).size < isizeMaxBytes)
    (hv : ValOk B W (.ref mu (.array (.int w s) n)) v) :
    ∃ p, v = .ptr p ∧ evalRvalueV2 tys ls m (.ref mu' (.slice (.int w s)))
        (.cast .unsize opnd (.ref mu' (.slice (.int w s)))) vt =
          .ok (.slicePtr p (UInt64.ofNat n), ls1, m) ∧
      ValOk B W (.ref mu' (.slice (.int w s)))
        (.slicePtr p (UInt64.ofNat n)) := by
  have hN : (UInt64.ofNat n).toNat = n := Nat.mod_eq_of_lt hLt
  induction ValOk.ref_inv hv with
  | inl hS =>
    exact match hS with
    | ⟨_, _, _, _, hT, _⟩ => by injection hT
  | inr hP =>
    exact match hP with
    | ⟨⟨a0, o, w0⟩, aid, hv, hw, hId, hPt⟩ => by
      have hw : w0 = .isize := hw
      have hId : a0 = some aid := hId
      subst hv
      subst hw
      subst hId
      have hS : SliceTo B W (Mutability.beq mu .mut) w
          ⟨some aid, o, .isize⟩ (UInt64.ofNat n) := hPt.toSlice hSz hN
      have hS' : SliceTo B W (Mutability.beq mu' .mut) w
          ⟨some aid, o, .isize⟩ (UInt64.ofNat n) := by
        cases mu <;> cases mu' <;>
          first
          | exact hS
          | exact hS.shared
          | injection hMu
      exact ⟨_, rfl, unsize_eval he hMu hLt ((hPt.ext h.ext).refValid .isize)
        ((hS'.ext h.ext).refValid s), .ref ⟨w, s, rfl, hS'⟩⟩

/-- `absUnsize` is sound. -/
theorem absUnsize_ok (hSup : LocalsSupported tys)
    (h : FrameOk W B tys st ls m) {vt : List VTableDesc} {opnd : Operand}
    {castTy : MirTy} {a : AV} {st' : List AS}
    (ha : absUnsize tys st opnd castTy = some (a, st')) :
    RvalOk W B tys vt ls m castTy (.cast .unsize opnd castTy) a st' := by
  unfold absUnsize at ha
  cases h1 : absOperand tys st opnd with
  | none => rw [h1] at ha; injection ha
  | some r =>
    exact match r, h1 with
    | (t, a1, st1), h1 => by
      rw [h1] at ha
      dsimp only at ha
      cases hr1 : asRef t with
      | none => rw [hr1] at ha; injection ha
      | some q1 =>
        exact match q1, hr1 with
        | (mu, pt), hr1 => by
          rw [hr1] at ha
          cases hr2 : asSliceRef castTy with
          | none => rw [hr2] at ha; injection ha
          | some q2 =>
            exact match q2, hr2 with
            | (mu', w', s'), hr2 => by
              rw [hr2] at ha
              dsimp only at ha
              cases hr3 : asIntArray pt with
              | none => rw [hr3] at ha; injection ha
              | some q3 =>
                exact match q3, hr3 with
                | (w, s, n), hr3 => by
                  rw [hr3] at ha
                  dsimp only at ha
                  cases hg : (IntWidth.beq w w' && (s == s') &&
                      !(Mutability.beq mu .shared &&
                        Mutability.beq mu' .mut) &&
                      Nat.blt (n * (intLayout w).size) isizeMaxBytes) with
                  | false => rw [hg] at ha; injection ha
                  | true =>
                    rw [hg] at ha
                    have e1 := asRef_eq hr1
                    have e2 := asSliceRef_eq hr2
                    have e3 := asIntArray_eq hr3
                    subst e1
                    subst e2
                    subst e3
                    have hSz := (nat_blt_iff _ _).mp (bool_and_right hg)
                    have g3 := bool_and_left hg
                    have hMu := bool_not_true_eq_false (bool_and_right g3)
                    have g2 := bool_and_left g3
                    have ew := intWidth_eq_of_beq (bool_and_left g2)
                    have es : s = s' := eq_of_beq (bool_and_right g2)
                    subst ew
                    subst es
                    have hPos : 0 < (intLayout w).size := by
                      cases w <;> decide
                    have hLt : n < Nat.pow 2 64 := by
                      refine Nat.lt_of_le_of_lt ?_
                        (Nat.lt_trans hSz (by decide))
                      have h := Nat.mul_le_mul_left n
                        (Nat.succ_le_of_lt hPos)
                      rw [Nat.mul_one] at h
                      exact h
                    have hN : (UInt64.ofNat n).toNat = n :=
                      Nat.mod_eq_of_lt hLt
                    exact match absOperand_ok hSup h h1 with
                    | ⟨v, ls1, he, hF, hAV, _⟩ => by
                      cases a1 with
                      | any =>
                        injection ha with ha
                        injection ha with h2 h3
                        subst h2
                        subst h3
                        exact match
                          unsize_ref (vt := vt) h he hMu hLt hSz hAV with
                        | ⟨_, _, hE, hR⟩ => ⟨_, ls1, m, hE, hF, hR⟩
                      | table lo hi k =>
                        injection ha with ha
                        injection ha with h2 h3
                        subst h2
                        subst h3
                        exact match unsize_ref (vt := vt) h he hMu hLt hSz
                            hAV.1 with
                        | ⟨p, hv, hE, hR⟩ => by
                          subst hv
                          refine ⟨_, ls1, m, hE, hF, hR, ?_⟩
                          have hT : Table W B lo hi
                              (.ref mu (.array (.int w s) n)) (.ptr p) k :=
                            hAV.2
                          cases hT with
                          | array hT =>
                            have hMu' : mu' = .shared := by
                              cases mu' with
                              | shared => rfl
                              | «mut» => injection hMu
                            subst hMu'
                            have hS : Table W B lo hi
                                (.ref .shared (.slice (.int w false)))
                                (.slicePtr p (UInt64.ofNat n))
                                (UInt64.ofNat n).toNat := .slice (by
                              rw [hN]
                              exact hT)
                            rw [hN] at hS
                            exact hS
                      | own k =>
                        exact match hAV with
                        | ⟨mu0, pt0, aid, hT, hB, hty, hl, hv⟩ => by
                          injection hT with e1 e2
                          subst e1
                          subst e2
                          subst hv
                          unfold unsizeAV at ha
                          dsimp only at ha
                          cases hst : Trusted.MirSemantics.getElem? st1 k with
                          | none => rw [hst] at ha; injection ha
                          | some sk =>
                            rw [hst] at ha
                            cases sk with
                            | cell c =>
                              injection ha with ha
                              injection ha with h2 h3
                              subst h2
                              subst h3
                              exact match hF.slot hty hst with
                              | ⟨sl, hl', hOk⟩ => by
                                exact match cell_sliceTo
                                      (mu := Mutability.beq mu'
                                    .mut) (W' := fun _ _ => True)
                                    (fun _ _ _ => True.intro) hB hOk with
                                | ⟨_, aid', hsl, hS⟩ => by
                                  subst hsl
                                  rw [hl] at hl'
                                  injection hl' with hl'
                                  injection hl' with hl'
                                  injection hl' with hl' _
                                  subst hl'
                                  exact ⟨_, ls1, m, unsize_eval he hMu hLt
                                    (own_refValid hF mu hty hst hB hl)
                                    (hS.refValid s), hF, mu', .int w s, aid,
                                    rfl, hB, hty, hl, rfl⟩
                            | _ => injection ha
                      | _ => injection ha

end

end Anneal.AutoV2
