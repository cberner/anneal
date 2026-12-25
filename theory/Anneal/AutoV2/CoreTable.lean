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
public import Anneal.AutoV2.Table
public import Anneal.AutoV2.CoreScalar
public import Anneal.AutoV2.CoreSlice

public section

/-!
# Unchecked reads of constant tables (`Anneal.AutoV2.CoreTable`)

`get_unchecked` has undefined behavior if the index is out of bounds. The
checker accepts it on a constant table of known length (`AV.table`) if the
range of the index shows that it is in bounds.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- Transfer of `get_unchecked` with an index. -/
@[expose] noncomputable def absTableGet (st : List AS)
    (args : List (MirTy × AV)) (dstTy : MirTy) : Option CoreRes :=
  match args with
  | [(t1, .table lo hi n), (t2, .range _ i)] =>
    match asSliceRef t1 with
    | some (_, w, false) =>
      if MirTy.beq dstTy (.ref .shared (.int w false)) && isUsize t2 &&
          Nat.blt i n then
        some ⟨.table lo hi 1, st, false⟩
      else none
    | _ => none
  | _ => none

section
variable {W : WriteSet} {B : MemoryState} {tys : List MirTy} {st : List AS}
  {ls : List LocalSlot} {m : MemoryState}

theorem getUnchecked_exec {body : Body} {w : IntWidth} {p q : PtrVal}
    {len : UInt64} {bits : BitVec 128}
    (hV : refValidInMem m .shared (.slice (.int w false)) (.slicePtr p len) =
      .ok ())
    (hi : (truncateBits .isize bits).toNat < len.toNat)
    (hA : ptrAddInMem m (intLayout w).size p
      (truncateBits .isize bits).toNat = .ok q) :
    coreExec body m .sliceGetUncheckedIndex
      [(.ref .shared (.slice (.int w false)), .slicePtr p len),
        (.int .isize false, .scalar ⟨.isize, false, bits⟩)]
      (.ref .shared (.int w false)) = .ok (.ptr q) m := by
  change (match (if !isSizedNoRefV2Ty (.int w false) ||
        !MirTy.beq (.int w false) (.int w false) then
      Except.error FaultKind.unsupported
    else if Mutability.beq .shared .shared && Mutability.beq .shared .mut then
      .error .undefined
    else match refValidInMem m .shared (.slice (.int w false))
        (.slicePtr p len) with
      | .error k => .error k
      | .ok () =>
        if !Nat.blt (truncateBits .isize bits).toNat len.toNat then
          .error .undefined
        else match layoutOfTyV2 (.int w false) with
          | none => .error .unsupported
          | some lay =>
            match ptrAddInMem m lay.size p (truncateBits .isize bits).toNat with
            | .error k => .error k
            | .ok p' => .ok (Val.ptr p')) with
    | .ok v => CoreCallOutcome.ok v m
    | .error k => .fault k) = _
  rw [mirTy_beq_refl, hV, nat_blt_true hi, layout_int]
  dsimp only
  rw [hA]
  cases w <;> rfl

/-- The reference to element `i` of a slice, and the arithmetic that finds
it. -/
theorem SliceTo.get {mu : Bool} {w : IntWidth} {p : PtrVal} {len : UInt64}
    (hS : SliceTo B W mu w p len) (hWf : MemWf m) (hExt : MemExt W B m)
    {i : Nat} (hi : i < len.toNat) :
    ∃ q, ptrAddInMem m (intLayout w).size p i = .ok q ∧
      q.allocId = p.allocId ∧ q.width = .isize ∧
      q.offsetBytes.toNat = p.offsetBytes.toNat + i * (intLayout w).size := by
  exact match hS.elem hi false, (hS.ext hExt).elem hi false with
  | ⟨aid, hq, _⟩, ⟨aid', hq', hP⟩ => by
    have hEq : aid = aid' := by
      rw [hq] at hq'
      injection hq'
    subst hEq
    exact match hP.alloc with
    | ⟨a, lay, hLay, _, ha, hl, _, _, hIn⟩ => by
      have hf : findAllocation aid m.allocations = some a := ha
      have hB := (hWf aid a ha).2
      have hLe : p.offsetBytes.toNat + i * (intLayout w).size ≤
          a.bytes.length := Nat.le_trans (Nat.le_add_right _ _) hIn
      have hD : i * (intLayout w).size < isizeMaxBytes :=
        Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hLe) hB
      refine ⟨movedBy p (i * (intLayout w).size), ?_, rfl, hS.1, ?_⟩
      · unfold ptrAddInMem movedBy
        dsimp only
        rw [nat_blt_true hD, hq]
        dsimp only
        rw [hf]
        dsimp only
        rw [hl, nat_ble_true hLe]
        rfl
      · exact toNat_uint64_ofNat_lt (Nat.lt_of_le_of_lt hLe
          (Nat.lt_trans hB (by decide)))

/-- `absTableGet` is sound. -/
theorem absTableGet_ok (h : FrameOk W B tys st ls m) {body : Body}
    {args : List (MirTy × AV)} {vs : List (MirTy × Val)}
    {dstTy : MirTy} {r : CoreRes} (ha : absTableGet st args dstTy = some r)
    (hArgs : ArgsOk W B tys ls args vs) :
    CoreOk W B tys ls m body .sliceGetUncheckedIndex vs dstTy r := by
  exact match args, ha, hArgs with
  | [(t1, .table lo hi n), (t2, .range l i)], ha, hArgs => by
    exact match hArgs.two with
    | ⟨v1, v2, hvs, h1, h2⟩ => by
      subst hvs
      unfold absTableGet at ha
      dsimp only at ha
      cases ht : asSliceRef t1 with
      | none => rw [ht] at ha; injection ha
      | some q =>
        exact match q, ht with
        | (_, _, true), ht => by rw [ht] at ha; injection ha
        | (mu, w, false), ht => by
          rw [ht] at ha
          dsimp only at ha
          cases hg : (MirTy.beq dstTy (.ref .shared (.int w false)) &&
              isUsize t2 && Nat.blt i n) with
          | false => rw [hg] at ha; injection ha
          | true =>
            rw [hg] at ha
            injection ha with ha
            subst ha
            have g1 := bool_and_left hg
            have e1 := asSliceRef_eq ht
            have e2 := mirTy_beq_sound _ _ (bool_and_left g1)
            have e3 := isUsize_eq (bool_and_right g1)
            subst e1
            subst e2
            subst e3
            exact match h1, h2 with
            | ⟨hV, hT⟩, ⟨w2, bits, hw2, hv2, hc, _, hle⟩ => by
              injection hw2 with hw2 _
              subst hw2
              subst hv2
              have hBits : truncateBits .isize bits = bits :=
                match int_check_inv hc with
                | ⟨_, he, hb⟩ => by
                  injection he with he
                  injection he with _ _ he
                  subst he
                  exact hb
              have hLt : bits.toNat < n :=
                Nat.lt_of_le_of_lt hle
                  ((nat_blt_iff _ _).mp (bool_and_right hg))
              cases hT with
              | @slice _ p len hT =>
                exact match hV.slice_ptr with
                | ⟨p', len', hv, hS⟩ => by
                  injection hv with hp hl
                  subst hp
                  subst hl
                  exact match hS.get h.wf h.ext hLt, hS.elem hLt false with
                  | ⟨q, hA, hq, hw, ho⟩, ⟨aid, hId, hP⟩ => by
                    refine .inr ⟨_, m, getUnchecked_exec
                      ((hS.ext h.ext).refValid (rm := .shared) false)
                      (by rw [hBits]; exact hLt) (by rw [hBits]; exact hA), h,
                      .ref ⟨hw, aid, hq.trans hId, ?_⟩,
                      .one (hT.elem hLt hq ho)⟩
                    rw [ho]
                    exact hP

end

end Anneal.AutoV2
