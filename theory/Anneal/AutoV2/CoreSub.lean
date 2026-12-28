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

public section

/-!
# Parts of a slice of integers (`Anneal.AutoV2.CoreSub`)

Indexing a slice with a range panics if the range is out of bounds. Otherwise
the result is a valid slice, too (`SliceTo.sub`).
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- Transfer of indexing with a range of type `rt`. -/
@[expose] noncomputable def absSubslice (st : List AS) (mu : Mutability)
    (elem rt : MirTy) (args : List (MirTy × AV)) (dstTy : MirTy) :
    Option CoreRes :=
  match asInt elem, args with
  | some (w, s), [(t1, a1), (t2, a2)] =>
    if a1.isFree && MirTy.beq t1 (.ref mu (.slice (.int w s))) &&
        (a2.isFree && MirTy.beq t2 rt) &&
        MirTy.beq dstTy (.ref mu (.slice (.int w s))) then
      some ⟨a1.lastPart, st, true⟩
    else none
  | _, _ => none

section
variable {W : WriteSet} {B : MemoryState} {tys : List MirTy} {st : List AS}
  {ls : List LocalSlot} {m : MemoryState}

/-- The elements from `i` to `j` of a slice. -/
theorem SliceTo.sub {mu : Bool} {w : IntWidth} {p : PtrVal} {len : UInt64}
    (hS : SliceTo B W mu w p len) (hWf : MemWf m) (hExt : MemExt W B m)
    {i j : Nat} (hij : i ≤ j) (hj : j ≤ len.toNat) :
    ∃ q, ptrAddInMem m (intLayout w).size p i = .ok q ∧
      SliceTo B W mu w q (UInt64.ofNat (j - i)) ∧
      (OffLimits W w p len → OffLimits W w q (UInt64.ofNat (j - i))) := by
  have hN : (UInt64.ofNat (j - i)).toNat = j - i :=
    toNat_uint64_ofNat_lt (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.sub_le j i) hj) len.toBitVec.isLt)
  exact match hS with
  | ⟨hw, hSz, .inl ⟨hp, h0, hNe, hAl⟩⟩ => by
    have hj0 : j = 0 := Nat.le_zero.mp (h0 ▸ hj)
    subst hj0
    have hi0 : i = 0 := Nat.le_zero.mp hij
    subst hi0
    refine ⟨p, ?_, ⟨hw, ?_, .inl ⟨hp, hN, hNe, hAl⟩⟩, fun _ aid k h => ?_⟩
    · unfold ptrAddInMem
      dsimp only
      rw [Nat.zero_mul, hp]
      rfl
    · rw [hN, Nat.sub_self, Nat.zero_mul]
      decide
    · rw [hp] at h
      injection h
  | ⟨hw, hSz, .inr ⟨aid, a, hp, ha, hLive, hMut, hAl, hIn, hInit, hWr⟩⟩ => by
    have hEnd : (j - i) * (intLayout w).size + i * (intLayout w).size =
        j * (intLayout w).size := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hij]
    have hjSz : j * (intLayout w).size ≤ len.toNat * (intLayout w).size :=
      Nat.mul_le_mul_right _ hj
    have hiSz : i * (intLayout w).size ≤ len.toNat * (intLayout w).size :=
      Nat.le_trans (Nat.mul_le_mul_right _ hij) hjSz
    have hStep : ∀ {k : Nat}, k < (j - i) * (intLayout w).size →
        i * (intLayout w).size + k < len.toNat * (intLayout w).size := by
      intro k hk
      refine Nat.lt_of_lt_of_le ?_ hjSz
      rw [← hEnd, Nat.add_comm]
      exact Nat.add_lt_add_right hk _
    have hLe : p.offsetBytes.toNat + i * (intLayout w).size ≤ a.bytes.length :=
      Nat.le_trans (Nat.add_le_add_left hiSz _) hIn
    exact match hExt.keep aid a ha with
    | ⟨a', ha', hEv⟩ => by
      have hSmall : a.bytes.length < isizeMaxBytes := by
        rw [← hEv.len]
        exact (hWf aid a' ha').2
      have hTo : (movedBy p (i * (intLayout w).size)).offsetBytes.toNat =
          p.offsetBytes.toNat + i * (intLayout w).size :=
        toNat_uint64_ofNat_lt (Nat.lt_trans
          (Nat.lt_of_le_of_lt hLe hSmall) (by decide))
      refine ⟨movedBy p (i * (intLayout w).size), ?_, ⟨hw, ?_,
        .inr ⟨aid, a, hp, ha, hLive, fun h hPos => hMut h ?_, ?_, ?_,
          fun k hk => ?_, fun h k hk => ?_⟩⟩, fun hO b k hb hk => ?_⟩
      · have hf : findAllocation aid m.allocations = some a' := ha'
        have hIn' : p.offsetBytes.toNat + i * (intLayout w).size ≤
            a'.bytes.length := by
          rw [hEv.len]
          exact hLe
        unfold ptrAddInMem movedBy
        dsimp only
        rw [nat_blt_true (Nat.lt_of_le_of_lt hiSz hSz), hp]
        dsimp only
        rw [hf]
        dsimp only
        rw [hEv.live.trans hLive, nat_ble_true hIn']
        rfl
      · rw [hN]
        exact Nat.lt_of_le_of_lt (Nat.le_trans
          (Nat.mul_le_mul_right _ (Nat.sub_le j i)) hjSz) hSz
      · rw [hN] at hPos
        exact Nat.lt_of_lt_of_le hPos (Nat.le_trans (Nat.sub_le j i) hj)
      · rw [hTo]
        exact isAligned_add hAl (Nat.le_refl _) (intSize_dvd w i)
      · rw [hTo, hN, Nat.add_assoc,
          Nat.add_comm (i * (intLayout w).size), hEnd]
        exact Nat.le_trans (Nat.add_le_add_left hjSz _) hIn
      · rw [hN] at hk
        rw [hTo, Nat.add_assoc]
        exact hInit _ (hStep hk)
      · rw [hN] at hk
        rw [hTo, Nat.add_assoc]
        exact hWr h _ (hStep hk)
      · rw [hN] at hk
        rw [hTo, Nat.add_assoc]
        exact hO b _ hb (hStep hk)

theorem subslice_exec {mu : Mutability} {w : IntWidth} {p : PtrVal}
    {len : UInt64} (hS : SliceTo B W (Mutability.beq mu .mut) w p len)
    (hWf : MemWf m) (hExt : MemExt W B m) (s : Bool) (i j : Nat) :
    execSliceSubsliceOutcome m mu mu (.int w s) p len i j = .panicked ∨
      ∃ q, execSliceSubsliceOutcome m mu mu (.int w s) p len i j =
          .ok (.slicePtr q (UInt64.ofNat (j - i))) m ∧
        SliceTo B W (Mutability.beq mu .mut) w q (UInt64.ofNat (j - i)) ∧
        (OffLimits W w p len → OffLimits W w q (UInt64.ofNat (j - i))) := by
  have hEq : execSliceSubsliceOutcome m mu mu (.int w s) p len i j =
      if !Nat.ble i j || !Nat.ble j len.toNat then .panicked
      else match ptrAddInMem m (intLayout w).size p i with
        | .error k => .fault k
        | .ok q => .ok (.slicePtr q (UInt64.ofNat (j - i))) m := by
    unfold execSliceSubsliceOutcome
    rw [show isSizedNoRefV2Ty (.int w s) = true from by cases w <;> rfl,
      show (Mutability.beq mu .shared && Mutability.beq mu .mut) = false from by
        cases mu <;> rfl, (hS.ext hExt).refValid s, layout_int]
    rfl
  rw [hEq]
  cases hg : (!Nat.ble i j || !Nat.ble j len.toNat) with
  | true => exact .inl rfl
  | false =>
    have h1 := or_false_inv hg
    have hij := (nat_ble_iff _ _).mp (bool_not_false_eq_true h1.1)
    have hj := (nat_ble_iff _ _).mp (bool_not_false_eq_true h1.2)
    exact match hS.sub hWf hExt hij hj with
    | ⟨q, hA, hT, hO⟩ => .inr ⟨q, by rw [hA]; rfl, hT, hO⟩

/-- `absSubslice` is sound for an operation that computes the elements from `i`
to `j` of a slice, where the range says what `i` and `j` are. -/
theorem absSubslice_ok (h : FrameOk W B tys st ls m) {body : Body}
    {op : CoreCallOp} {mu : Mutability} {elem rt : MirTy}
    {args : List (MirTy × AV)} {vs : List (MirTy × Val)} {dstTy : MirTy}
    {r : CoreRes} (hRt : isLeafTy rt = true)
    (hRun : ∀ {w : IntWidth} {s : Bool} {v : Val} (p : PtrVal) (len : UInt64),
      elem = .int w s → checkValV2 v rt = true →
        ∃ i j, coreExec body m op
            [(.ref mu (.slice (.int w s)), .slicePtr p len), (rt, v)]
            (.ref mu (.slice (.int w s))) =
          execSliceSubsliceOutcome m mu mu (.int w s) p len i j)
    (ha : absSubslice st mu elem rt args dstTy = some r)
    (hArgs : ArgsOk W B tys ls args vs) :
    CoreOk W B tys ls m body op vs dstTy r := by
  unfold absSubslice at ha
  cases hE : asInt elem with
  | none => rw [hE] at ha; injection ha
  | some q =>
    exact match q, hE with
    | (w, s), hE => by
      rw [hE] at ha
      exact match args, ha, hArgs with
      | [], ha, _ => by injection ha
      | [_], ha, _ => by injection ha
      | _ :: _ :: _ :: _, ha, _ => by injection ha
      | [(t1, a1), (t2, a2)], ha, hArgs => by
        exact match hArgs.two with
        | ⟨v1, v2, hvs, h1, h2⟩ => by
          subst hvs
          dsimp only at ha
          cases hg : (a1.isFree && MirTy.beq t1 (.ref mu (.slice (.int w s))) &&
              (a2.isFree && MirTy.beq t2 rt) &&
              MirTy.beq dstTy (.ref mu (.slice (.int w s)))) with
          | false => rw [hg] at ha; injection ha
          | true =>
            rw [hg] at ha
            injection ha with ha
            subst ha
            have g1 := bool_and_left (bool_and_left hg)
            have g2 := bool_and_right (bool_and_left hg)
            have e1 := mirTy_beq_sound _ _ (bool_and_right g1)
            have e2 := mirTy_beq_sound _ _ (bool_and_right g2)
            have e3 := mirTy_beq_sound _ _ (bool_and_right hg)
            subst e1
            subst e2
            subst e3
            exact match (h1.free (bool_and_left g1)).slice_ptr with
            | ⟨p, len, hv, hS⟩ => by
              subst hv
              exact match hRun p len (asInt_eq hE)
                ((h2.free (bool_and_left g2)).leaf hRt).2 with
              | ⟨i, j, hX⟩ => by
                induction subslice_exec hS h.wf h.ext s i j with
                | inl hP => exact .inl ⟨rfl, hX.trans hP⟩
                | inr hOk =>
                  exact match hOk with
                  | ⟨q, hR, hT, hO⟩ => by
                    refine .inr ⟨_, m, hX.trans hR, h, ?_⟩
                    have hV : ValOk B W (.ref mu (.slice (.int w s)))
                        (.slicePtr q (UInt64.ofNat (j - i))) :=
                      .ref ⟨w, s, rfl, hT⟩
                    cases a1 with
                    | apart =>
                      refine ⟨hV, ?_⟩
                      cases h1.2 with
                      | slice h1 => exact .slice (hO h1)
                    | _ => exact hV

/-- `RangeTo<usize>` and `RangeFrom<usize>` hold one bound. -/
theorem half_range_inv {v : Val} :
    (checkValV2 v (.rangeTo (.int .isize false)) = true →
      ∃ j, v = .rangeTo j) ∧
    (checkValV2 v (.rangeFrom (.int .isize false)) = true →
      ∃ i, v = .rangeFrom i) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · cases v with
    | optionVal o => cases o <;> injection h
    | boxPtr p len => cases len <;> injection h
    | _ => first | exact ⟨_, rfl⟩ | injection h
  · cases v with
    | optionVal o => cases o <;> injection h
    | boxPtr p len => cases len <;> injection h
    | _ => first | exact ⟨_, rfl⟩ | injection h

theorem range_inv {v : Val}
    (h : checkValV2 v (.range (.int .isize false)) = true) :
    ∃ i j, v = .range i j := by
  cases v with
  | optionVal o => cases o <;> injection h
  | boxPtr p len => cases len <;> injection h
  | _ => first | exact ⟨_, _, rfl⟩ | injection h

/-- The checks of the types that index operations make. -/
theorem index_types {mu : Mutability} {w : IntWidth} {s : Bool} :
    (!MirTy.beq (.int w s) (.int w s) || !MirTy.beq (.int w s) (.int w s) ||
      !Mutability.beq mu mu) = false := by
  rw [mirTy_beq_refl]
  cases mu <;> rfl

theorem absIndexRange_ok (h : FrameOk W B tys st ls m) {body : Body}
    {mu : Mutability} {elem : MirTy} {args : List (MirTy × AV)}
    {vs : List (MirTy × Val)} {dstTy : MirTy} {r : CoreRes}
    (ha : absSubslice st mu elem (.range (.int .isize false)) args dstTy =
      some r) (hArgs : ArgsOk W B tys ls args vs) :
    CoreOk W B tys ls m body (.sliceIndexRange mu elem) vs dstTy r := by
  refine absSubslice_ok h rfl (fun {w s v} p len hE hC => ?_) ha hArgs
  subst hE
  exact match range_inv hC with
  | ⟨i, j, hv⟩ => by
    subst hv
    refine ⟨i.toNat, j.toNat, ?_⟩
    change (if !MirTy.beq (.int w s) (.int w s) ||
      !MirTy.beq (.int w s) (.int w s) || !Mutability.beq mu mu then
        CoreCallOutcome.fault .unsupported else _) = _
    rw [index_types]
    rfl

theorem absIndexRangeFrom_ok (h : FrameOk W B tys st ls m) {body : Body}
    {mu : Mutability} {elem : MirTy} {args : List (MirTy × AV)}
    {vs : List (MirTy × Val)} {dstTy : MirTy} {r : CoreRes}
    (ha : absSubslice st mu elem (.rangeFrom (.int .isize false)) args dstTy =
      some r) (hArgs : ArgsOk W B tys ls args vs) :
    CoreOk W B tys ls m body (.sliceIndexRangeFrom mu elem) vs dstTy r := by
  refine absSubslice_ok h rfl (fun {w s v} p len hE hC => ?_) ha hArgs
  subst hE
  exact match half_range_inv.2 hC with
  | ⟨i, hv⟩ => by
    subst hv
    refine ⟨i.toNat, len.toNat, ?_⟩
    change (if !MirTy.beq (.int w s) (.int w s) ||
      !MirTy.beq (.int w s) (.int w s) || !Mutability.beq mu mu then
        CoreCallOutcome.fault .unsupported else _) = _
    rw [index_types]
    rfl

theorem absIndexRangeTo_ok (h : FrameOk W B tys st ls m) {body : Body}
    {mu : Mutability} {elem : MirTy} {args : List (MirTy × AV)}
    {vs : List (MirTy × Val)} {dstTy : MirTy} {r : CoreRes}
    (ha : absSubslice st mu elem (.rangeTo (.int .isize false)) args dstTy =
      some r) (hArgs : ArgsOk W B tys ls args vs) :
    CoreOk W B tys ls m body (.sliceIndexRangeTo mu elem) vs dstTy r := by
  refine absSubslice_ok h rfl (fun {w s v} p len hE hC => ?_) ha hArgs
  subst hE
  exact match half_range_inv.1 hC with
  | ⟨j, hv⟩ => by
    subst hv
    refine ⟨0, j.toNat, ?_⟩
    change (if !MirTy.beq (.int w s) (.int w s) ||
      !MirTy.beq (.int w s) (.int w s) || !Mutability.beq mu mu then
        CoreCallOutcome.fault .unsupported else _) = _
    rw [index_types]
    rfl

end

end Anneal.AutoV2
