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
public import Anneal.MirWp.Scalars
public import Anneal.MirWp.Reflection
public import Anneal.AutoV2.Lists
public import Anneal.AutoV2.Memory
public import Anneal.AutoV2.Region
public import Anneal.AutoV2.Values
public import Anneal.AutoV2.Shape
public import Anneal.AutoV2.Frame
public import Anneal.AutoV2.Load
public import Anneal.AutoV2.Operand
public import Anneal.AutoV2.Args
public import Anneal.AutoV2.Borrow
public import Anneal.AutoV2.Scalar

public section

/-!
# Scalar rvalues (`Anneal.AutoV2.ScalarRvalue`)

Transfer functions for binary and unary operations and integer casts. A
comparison of a local with an operand of known range yields a `test`, which a
branch or an assertion turns into a range for that local. A comparison with the
length of a slice yields a fact about that slice.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- Bound of every unsigned integer. -/
@[expose] def maxBits : Nat := 340282366920938463463374607431768211455

/-- Interval of an unsigned integer. -/
@[expose] def AV.lo : AV → Nat
  | .range lo _ => lo
  | _ => 0

/-- Interval of an unsigned integer. -/
@[expose] def AV.hi : AV → Nat
  | .range _ hi => hi
  | _ => maxBits

/-- Lower bound of an integer different from every value in `lo..=hi`. -/
@[expose] noncomputable def loNe (lo hi : Nat) : Nat :=
  if Nat.beq lo 0 && Nat.beq hi 0 then 1 else 0

/-- What comparing local `k` with an integer in `lo..=hi` says about `k`. -/
@[expose] noncomputable def testOf (k : LocalId) (op : BinOp) (lo hi : Nat) :
    AV :=
  match op with
  | .eq => .test k lo hi (loNe lo hi) maxBits
  | .ne => .test k (loNe lo hi) maxBits lo hi
  | .lt => .test k 0 (hi - 1) lo maxBits
  | .le => .test k 0 hi (lo + 1) maxBits
  | .gt => .test k (lo + 1) maxBits 0 hi
  | .ge => .test k lo maxBits 0 (hi - 1)
  | _ => .any

/-- A comparison operator. -/
@[expose] def isCompare : BinOp → Bool
  | .eq | .ne | .lt | .le | .gt | .ge => true
  | _ => false

/-- The local that an operand copies. -/
@[expose] def copiedLocal : Operand → Option LocalId
  | .copy place =>
    match place.projection with
    | [] => some place.localId
    | _ :: _ => none
  | _ => none

/-- The local holds a value outside memory. -/
@[expose] noncomputable def isValSlot (st : List AS) (k : LocalId) : Bool :=
  match Trusted.MirSemantics.getElem? st k with
  | some (.val _) => true
  | _ => false

/-- Comparing the integer in a local with the length of a slice is a bounds
check. `a` describes the comparison if the right operand, which `ar` describes,
is no length. -/
@[expose] def boundOf (op : BinOp) (ar a : AV) : AV :=
  match op, ar, a with
  | .lt, .rel (.len j), .test k _ _ _ _ => .rel (.below k j)
  | _, _, a => a

/-- Description of the result of comparing `lhs` with `rhs`. -/
@[expose] noncomputable def absTest (st : List AS) (op : BinOp)
    (lhs rhs : Operand) (tl : MirTy) (ar : AV) : AV :=
  match copiedLocal lhs, asInt tl with
  | some k, some (_, false) =>
    if isCompare op && isValSlot st k then
      match forgetMoved [rhs] (testOf k op ar.lo ar.hi) with
      | some a => boundOf op ar a
      | none => .any
    else .any
  | _, _ => .any

/-- Description of an unsigned integer of width `w` that is between `lo` and
`hi`, unless it wrapped around. -/
@[expose] noncomputable def fitRange (w : IntWidth) (lo hi : Nat) : AV :=
  if Nat.blt hi (Anneal.MirWp.intWidthModulus w) then .range lo hi else .any

/-- Description of the sum, the difference or the product of two unsigned
integers of width `w`. -/
@[expose] noncomputable def arithAV (op : BinOp) (w : IntWidth) (al ar : AV) :
    AV :=
  match op with
  | .add => fitRange w (al.lo + ar.lo) (al.hi + ar.hi)
  | .mul => fitRange w (al.lo * ar.lo) (al.hi * ar.hi)
  | .sub =>
    if Nat.ble ar.hi al.lo then fitRange w (al.lo - ar.hi) (al.hi - ar.lo)
    else .any
  | _ => .any

/-- Description of the result of an operation that `binTy` supports. -/
@[expose] noncomputable def binAV (st : List AS) (op : BinOp)
    (lhs rhs : Operand) (tl : MirTy) (al ar : AV) : AV :=
  if isCompare op then absTest st op lhs rhs tl ar
  else
    match asInt tl with
    | some (w, false) => arithAV op w al ar
    | _ => .any

/-- Division and remainder of unsigned integers by a divisor that is not
zero. -/
@[expose] noncomputable def isSafeDiv (op : BinOp) (tl tr : MirTy) (ar : AV) :
    Bool :=
  match op, asInt tl with
  | .div, some (_, false) | .rem, some (_, false) =>
    sameInt tl tr && Nat.blt 0 ar.lo
  | _, _ => false

/-- Result type and description of a binary operation, and the frame after
it. -/
@[expose] noncomputable def absBinop (tys : List MirTy) (st : List AS)
    (op : BinOp) (lhs rhs : Operand) : Option (MirTy × AV × List AS) :=
  match absOperand tys st lhs with
  | none => none
  | some (tl, al, st1) =>
    match absOperand tys st1 rhs with
    | none => none
    | some (tr, ar, st2) =>
      match binTy op tl tr with
      | some t => some (t, binAV st op lhs rhs tl al ar, st2)
      | none => if isSafeDiv op tl tr ar then some (tl, .any, st2) else none

section
variable {W : WriteSet} {B : MemoryState} {tys : List MirTy} {st : List AS}
  {ls : List LocalSlot} {m : MemoryState}

/-- A well-typed integer or boolean is a valid value. -/
theorem valOk_scalar {ty : MirTy} {v : Val}
    (ht : ((asInt ty).isSome || isBoolTy ty) = true)
    (hc : checkValV2 v ty = true) : ValOk B W ty v := by
  induction (bool_or_eq_true_iff _ _).mp ht with
  | inl hi =>
    exact match isSome_inv hi with
    | ⟨w, s, h⟩ => by subst h; exact valOk_of_copyData B W rfl hc
  | inr hb =>
    have h := isBoolTy_eq hb
    subst h
    exact match bool_check_inv hc with
    | ⟨b, hv⟩ => by subst hv; exact .plain rfl rfl

theorem isPrim_scalar {ty : MirTy}
    (ht : ((asInt ty).isSome || isBoolTy ty) = true) :
    isPrimitiveReadableTy ty = true := by
  induction (bool_or_eq_true_iff _ _).mp ht with
  | inl hi =>
    exact match isSome_inv hi with
    | ⟨w, s, h⟩ => by subst h; rfl
  | inr hb => rw [isBoolTy_eq hb]; rfl

theorem toNat_le_max (b : BitVec 128) : b.toNat ≤ maxBits :=
  Nat.le_of_lt_succ (show b.toNat < maxBits + 1 from b.isLt)

/-- The interval of a description bounds the integer. -/
theorem AVOk.interval {a : AV} {w : IntWidth} {bits : BitVec 128}
    (h : AVOk W B tys ls (.int w false) a (.scalar ⟨w, false, bits⟩)) :
    a.lo ≤ bits.toNat ∧ bits.toNat ≤ a.hi := by
  induction a with
  | range lo hi =>
    exact match h with
    | ⟨_, bits', _, hv, _, h1, h2⟩ => by
      injection hv with hv
      injection hv with _ _ hb
      subst hb
      exact ⟨h1, h2⟩
  | _ => exact ⟨Nat.zero_le _, toNat_le_max bits⟩

theorem le_pred_of_lt' {a b : Nat} (h : a < b) : a ≤ b - 1 :=
  Nat.le_sub_one_of_lt h

theorem loNe_le {x y lo hi : Nat} (hne : x ≠ y) (h1 : lo ≤ y) (h2 : y ≤ hi) :
    loNe lo hi ≤ x := by
  unfold loNe
  induction hb : (Nat.beq lo 0 && Nat.beq hi 0) with
  | false => exact Nat.zero_le _
  | true =>
    have hh := nat_eq_of_beq (bool_and_right hb)
    subst hh
    have hy : y = 0 := Nat.le_antisymm h2 (Nat.zero_le _)
    subst hy
    exact Nat.pos_of_ne_zero hne

theorem isCompare_cases {op : BinOp} (h : isCompare op = true) :
    op = .eq ∨ op = .ne ∨ op = .lt ∨ op = .le ∨ op = .gt ∨ op = .ge := by
  induction op with
  | eq => exact .inl rfl
  | ne => exact .inr (.inl rfl)
  | lt => exact .inr (.inr (.inl rfl))
  | le => exact .inr (.inr (.inr (.inl rfl)))
  | gt => exact .inr (.inr (.inr (.inr (.inl rfl))))
  | ge => exact .inr (.inr (.inr (.inr (.inr rfl))))
  | _ => injection h

/-- `testOf` describes the result of the comparison. -/
theorem testOf_ok {op : BinOp} {k : LocalId} {w : IntWidth}
    {b1 b2 : BitVec 128} {lo hi : Nat} {v : Val}
    (hop : isCompare op = true)
    (ht : Trusted.MirSemantics.getElem? tys k = some (.int w false))
    (hl : Trusted.MirSemantics.getElem? ls k =
      some (.immediate (some (.scalar ⟨w, false, b1⟩))))
    (h1 : truncateBits w b1 = b1) (h2 : truncateBits w b2 = b2)
    (hlo : lo ≤ b2.toNat) (hhi : b2.toNat ≤ hi)
    (hv : evalBinOp op (.scalar ⟨w, false, b1⟩) (.scalar ⟨w, false, b2⟩) =
      .ok v) :
    AVOk W B tys ls .bool (testOf k op lo hi) v := by
  have hMk : ∀ {b : Bool} {tlo thi flo fhi : Nat}, v = .bool b →
      (b = true → tlo ≤ b1.toNat ∧ b1.toNat ≤ thi) →
      (b = false → flo ≤ b1.toNat ∧ b1.toNat ≤ fhi) →
      AVOk W B tys ls .bool (.test k tlo thi flo fhi) v :=
    fun hb ht1 hf1 => ⟨rfl, _, w, b1, hb, ht, hl, ht1, hf1⟩
  have hBeqT : Nat.beq b1.toNat b2.toNat = true →
      lo ≤ b1.toNat ∧ b1.toNat ≤ hi := fun h => by
    rw [nat_eq_of_beq h]
    exact ⟨hlo, hhi⟩
  have hBeqF : Nat.beq b1.toNat b2.toNat = false →
      loNe lo hi ≤ b1.toNat ∧ b1.toNat ≤ maxBits := fun h =>
    ⟨loNe_le (fun he => by rw [he, nat_beq_refl] at h; injection h) hlo hhi,
      toNat_le_max b1⟩
  induction isCompare_cases hop with
  | inl h =>
    subst h
    rw [evalBinOp_eq h1 h2] at hv
    injection hv with hv
    exact hMk hv.symm hBeqT hBeqF
  | inr h =>
    induction h with
    | inl h =>
      subst h
      rw [evalBinOp_ne h1 h2] at hv
      injection hv with hv
      refine hMk hv.symm (fun h => hBeqF ?_) (fun h => hBeqT ?_)
      · induction hb : Nat.beq b1.toNat b2.toNat with
        | false => rfl
        | true => rw [hb] at h; injection h
      · induction hb : Nat.beq b1.toNat b2.toNat with
        | true => rfl
        | false => rw [hb] at h; injection h
    | inr h =>
      induction h with
      | inl h =>
        subst h
        rw [evalBinOp_lt h1 h2] at hv
        injection hv with hv
        refine hMk hv.symm (fun h => ⟨Nat.zero_le _, ?_⟩)
          (fun h => ⟨?_, toNat_le_max b1⟩)
        · exact le_pred_of_lt' (Nat.lt_of_lt_of_le
            ((nat_blt_iff _ _).mp h) hhi)
        · refine Nat.le_trans hlo (Nat.le_of_not_lt fun hlt => ?_)
          rw [(nat_blt_iff _ _).mpr hlt] at h
          injection h
      | inr h =>
        induction h with
        | inl h =>
          subst h
          rw [evalBinOp_le h1 h2] at hv
          injection hv with hv
          refine hMk hv.symm (fun h => ⟨Nat.zero_le _, ?_⟩)
            (fun h => ⟨?_, toNat_le_max b1⟩)
          · exact Nat.le_trans (Nat.le_of_ble_eq_true h) hhi
          · refine Nat.le_trans (Nat.succ_le_succ hlo)
              (Nat.lt_of_not_le fun hle => ?_)
            rw [Nat.ble_eq_true_of_le hle] at h
            injection h
        | inr h =>
          induction h with
          | inl h =>
            subst h
            rw [evalBinOp_gt h1 h2] at hv
            injection hv with hv
            refine hMk hv.symm (fun h => ⟨?_, toNat_le_max b1⟩)
              (fun h => ⟨Nat.zero_le _, ?_⟩)
            · exact Nat.le_trans (Nat.succ_le_succ hlo)
                ((nat_blt_iff _ _).mp h)
            · refine Nat.le_trans (Nat.le_of_not_lt fun hlt => ?_) hhi
              rw [(nat_blt_iff _ _).mpr hlt] at h
              injection h
          | inr h =>
            subst h
            rw [evalBinOp_ge h1 h2] at hv
            injection hv with hv
            refine hMk hv.symm (fun h => ⟨?_, toNat_le_max b1⟩)
              (fun h => ⟨Nat.zero_le _, ?_⟩)
            · exact Nat.le_trans hlo (Nat.le_of_ble_eq_true h)
            · refine le_pred_of_lt' (Nat.lt_of_lt_of_le
                (Nat.lt_of_not_le fun hle => ?_) hhi)
              rw [Nat.ble_eq_true_of_le hle] at h
              injection h

theorem binTy_scalar {op : BinOp} {tl tr t : MirTy}
    (h : binTy op tl tr = some t) :
    ((asInt tl).isSome || isBoolTy tl) = true ∧
      ((asInt tr).isSome || isBoolTy tr) = true ∧
      ((asInt t).isSome || isBoolTy t) = true ∧
      (isCompare op = true → t = .bool) := by
  have hOut : (asInt t).isSome = true ∨ isBoolTy t = true →
      ((asInt t).isSome || isBoolTy t) = true :=
    fun h => (bool_or_eq_true_iff _ _).mpr h
  induction binTy_cases h with
  | inl hI =>
    exact match sameInt_inv hI with
    | ⟨w, s, h1, h2⟩ => by
      subst h1
      subst h2
      refine ⟨rfl, rfl, ?_, ?_⟩
      · induction binTy_sameInt h with
        | inl hc => rw [hc.2]; rfl
        | inr h' =>
          induction h' with
          | inl hb => rw [hb.2]; rfl
          | inr h' =>
            induction h' with
            | inl ha => rw [ha.2]; rfl
            | inr hs => rw [hs.2]; rfl
      · intro hop
        induction binTy_sameInt h with
        | inl hc => exact hc.2
        | inr h' =>
          have hNo : ∀ {o : BinOp}, op = o → isCompare o = false → t = .bool :=
            fun he hf => by
              subst he
              rw [hf] at hop
              injection hop
          induction h' with
          | inl hb =>
            induction hb.1 with
            | inl h => exact hNo h rfl
            | inr h =>
              induction h with
              | inl h => exact hNo h rfl
              | inr h => exact hNo h rfl
          | inr h' =>
            induction h' with
            | inl ha =>
              induction ha.1 with
              | inl h => exact hNo h rfl
              | inr h =>
                induction h with
                | inl h => exact hNo h rfl
                | inr h => exact hNo h rfl
            | inr hs =>
              induction hs.1 with
              | inl h => exact hNo h rfl
              | inr h => exact hNo h rfl
  | inr h' =>
    induction h' with
    | inl hB =>
      exact match hB with
      | ⟨h1, h2⟩ => by
        subst h1
        subst h2
        exact match bool_binop_ok true true h with
        | ⟨_, _, ht⟩ => by subst ht; exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
    | inr hS =>
      exact match hS with
      | ⟨ho, ht, h1, h2⟩ => by
        subst ht
        refine ⟨(bool_or_eq_true_iff _ _).mpr (.inl h1),
          (bool_or_eq_true_iff _ _).mpr (.inl h2),
          (bool_or_eq_true_iff _ _).mpr (.inl h1), ?_⟩
        intro hop
        induction ho with
        | inl h => subst h; injection hop
        | inr h => subst h; injection hop

/-- An operand that copies a whole local reads its slot. -/
theorem copiedLocal_inv {op : Operand} {k : LocalId}
    (h : copiedLocal op = some k) : op = .copy ⟨k, []⟩ := by
  induction op with
  | copy place =>
    exact match place, h with
    | ⟨j, []⟩, h => by injection h with h; subst h; rfl
    | ⟨j, _ :: _⟩, h => by injection h
  | _ => injection h

/-- Copying a local that is not in memory returns the value in its slot. -/
theorem copy_local_inv (hSup : LocalsSupported tys)
    (h : FrameOk W B tys st ls m) {k : LocalId} {tl : MirTy} {vl : Val}
    {ls1 : List LocalSlot} (hv : isValSlot st k = true)
    (he : evalOperandToSlotV2 tys ls m (.copy ⟨k, []⟩) =
      .ok (tl, some vl, ls1, m)) :
    Trusted.MirSemantics.getElem? tys k = some tl ∧
      Trusted.MirSemantics.getElem? ls k = some (.immediate (some vl)) ∧
      ls1 = ls := by
  unfold evalOperandToSlotV2 readPlaceV2 at he
  dsimp only at he
  induction hty : Trusted.MirSemantics.getElem? tys k with
  | none => rw [hty] at he; injection he
  | some tk =>
    unfold isValSlot at hv
    induction hst : Trusted.MirSemantics.getElem? st k with
    | none => rw [hst] at hv; injection hv
    | some s =>
      rw [hst] at hv
      induction s with
      | val b =>
        exact match h.slot hty hst with
        | ⟨sl, hl, v, hsl, _⟩ => by
          subst hsl
          rw [hty, hl] at he
          dsimp only at he
          rw [localRead_ok (hSup k _ hty)] at he
          injection he with he
          injection he with h1 he
          injection he with h2 he
          injection he with h3 _
          injection h2 with h2
          subst h1
          subst h2
          exact ⟨rfl, hl, h3.symm⟩
      | _ => injection hv

/-- Moving out of an operand either keeps a `test` of local `k` or forgets it,
whatever the test says. -/
theorem forgetMoved_test (rhs : Operand) (k : LocalId) :
    (∀ a b c d, forgetMoved [rhs] (.test k a b c d) =
      some (.test k a b c d)) ∨
    ∀ a b c d, forgetMoved [rhs] (.test k a b c d) = some .any := by
  induction rhs with
  | move place =>
    have hE : ∀ a b c d, forgetMoved [.move place] (.test k a b c d) =
        match (if Nat.beq k place.localId then some .any
          else some (.test k a b c d) : Option AV) with
        | some a' => some a'
        | none => none := fun _ _ _ _ => rfl
    induction hb : Nat.beq k place.localId with
    | true => exact .inr (fun a b c d => by rw [hE, hb]; rfl)
    | false => exact .inl (fun a b c d => by rw [hE, hb]; rfl)
  | copy place => exact .inl (fun _ _ _ _ => rfl)
  | constant c => exact .inl (fun _ _ _ _ => rfl)

/-- `boundOf` describes the result of a comparison. `ls1` are the slots before
the right operand is evaluated, and `ls2` those after it. -/
theorem boundOf_ok {op : BinOp} {rhs : Operand} {k : LocalId} {w : IntWidth}
    {b1 b2 : BitVec 128} {ar a a' : AV} {v : Val} {ls1 ls2 : List LocalSlot}
    (hop : isCompare op = true)
    (h1 : truncateBits w b1 = b1) (h2 : truncateBits w b2 = b2)
    (hty : Trusted.MirSemantics.getElem? tys k = some (.int w false))
    (hl : Trusted.MirSemantics.getElem? ls1 k =
      some (.immediate (some (.scalar ⟨w, false, b1⟩))))
    (hAr : AVOk W B tys ls2 (.int w false) ar (.scalar ⟨w, false, b2⟩))
    (hT : ∀ {b b' : AV} {t : MirTy} {u : Val}, AVOk W B tys ls1 t b u →
      forgetMoved [rhs] b = some b' → AVOk W B tys ls2 t b' u)
    (hv : evalBinOp op (.scalar ⟨w, false, b1⟩) (.scalar ⟨w, false, b2⟩) =
      .ok v)
    (ha : a = testOf k op ar.lo ar.hi) (hf : forgetMoved [rhs] a = some a')
    (hAV : AVOk W B tys ls2 .bool a' v) :
    AVOk W B tys ls2 .bool (boundOf op ar a') v := by
  induction op with
  | lt =>
    induction ar with
    | rel r =>
      induction r with
      | len j =>
        have ha' : a = .test k 0 (AV.hi (.rel (.len j)) - 1)
            (AV.lo (.rel (.len j))) maxBits := ha
        rw [ha'] at hf
        induction forgetMoved_test rhs k with
        | inr hAll =>
          rw [hAll] at hf
          injection hf with hf
          subst hf
          exact hAV
        | inl hAll =>
          rw [hAll] at hf
          injection hf with hf
          subst hf
          rw [evalBinOp_lt h1 h2] at hv
          injection hv with hv
          have hPin : AVOk W B tys ls1 .bool
              (.test k b1.toNat b1.toNat b1.toNat b1.toNat) v :=
            ⟨rfl, _, w, b1, hv.symm, hty, hl,
              fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩,
              fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩⟩
          exact match hT hPin (hAll _ _ _ _), hAr with
          | ⟨_, b, w', bits, hvb, hty', hl', hTr, hFa⟩,
            ⟨bits2, hEq, hv2, _, hS⟩ => by
            injection hEq with e1 _
            subst e1
            rw [hty] at hty'
            injection hty' with hty'
            injection hty' with e1 _
            subst e1
            injection hv2 with hv2
            injection hv2 with _ _ e2
            subst e2
            have hBits : bits.toNat = b1.toNat := by
              induction b with
              | true => exact Nat.le_antisymm (hTr rfl).2 (hTr rfl).1
              | false => exact Nat.le_antisymm (hFa rfl).2 (hFa rfl).1
            refine ⟨b, bits, b2.toNat, rfl, hvb, hty, hl', hS, fun hb => ?_⟩
            rw [hb, ← hv] at hvb
            injection hvb with hvb
            rw [hBits]
            exact (nat_blt_iff _ _).mp hvb
      | _ => exact hAV
    | _ => exact hAV
  | _ => exact hAV

/-- `absTest` describes the result of a comparison. `ls1` are the slots before
the right operand is evaluated, and `ls2` those after it. -/
theorem absTest_ok (hSup : LocalsSupported tys)
    (h : FrameOk W B tys st ls m) {op : BinOp} {lhs rhs : Operand}
    {tl tr t : MirTy} {al ar : AV} {vl vr v : Val} {ls1 ls2 : List LocalSlot}
    (h3 : binTy op tl tr = some t)
    (hel : evalOperandToSlotV2 tys ls m lhs = .ok (tl, some vl, ls1, m))
    (hAl : AVOk W B tys ls1 tl al vl) (hAr : AVOk W B tys ls2 tr ar vr)
    (hT : ∀ {b b' : AV} {t : MirTy} {u : Val}, AVOk W B tys ls1 t b u →
      forgetMoved [rhs] b = some b' → AVOk W B tys ls2 t b' u)
    (hv : evalBinOp op vl vr = .ok v) (hAny : AVOk W B tys ls2 t .any v) :
    AVOk W B tys ls2 t (absTest st op lhs rhs tl ar) v := by
  have hPS := binTy_scalar h3
  unfold absTest
  induction hk : copiedLocal lhs with
  | none => exact hAny
  | some k =>
    induction hi : asInt tl with
    | none => exact hAny
    | some p =>
      exact match p, hi with
      | (w, true), hi => by exact hAny
      | (w, false), hi => by
        dsimp only
        induction hg : (isCompare op && isValSlot st k) with
        | false => exact hAny
        | true =>
          change AVOk W B tys ls2 t (match
              forgetMoved [rhs] (testOf k op ar.lo ar.hi) with
            | some a => boundOf op ar a
            | none => .any) v
          induction hf : forgetMoved [rhs]
              (testOf k op ar.lo ar.hi) with
          | none => exact hAny
          | some a' =>
            dsimp only
            have hc1 := bool_and_left hg
            rw [copiedLocal_inv hk] at hel
            exact match copy_local_inv hSup h
                  (bool_and_right hg)
              hel with
            | ⟨hk1, hk2, hk3⟩ => by
              subst hk3
              have htl := asInt_eq hi
              subst htl
              exact match binTy_cases h3 with
              | .inr (.inl hB) => by injection hB.1
              | .inr (.inr ⟨ho, _⟩) => by
                induction ho with
                | inl ho => subst ho; injection hc1
                | inr ho => subst ho; injection hc1
              | .inl hI => by
                exact match sameInt_inv hI with
                | ⟨w', s', h4, h5⟩ => by
                  injection h4 with h4 h6
                  subst h4
                  subst h6
                  subst h5
                  exact match int_check_inv hAl.check,
                    int_check_inv hAr.check with
                  | ⟨b1, hv1, hw1⟩, ⟨b2, hv2, hw2⟩ => by
                    subst hv1
                    subst hv2
                    have hR := hAr.interval
                    rw [hPS.2.2.2 hc1]
                    exact boundOf_ok hc1 hw1 hw2 hk1 hk2 hAr hT
                      hv rfl hf (hT (testOf_ok hc1 hk1 hk2 hw1
                        hw2 hR.1 hR.2 hv) hf)

/-- `fitRange` describes a number that `x` wraps to. -/
theorem fitRange_ok {w : IntWidth} {lo hi x : Nat} (h1 : lo ≤ x) (h2 : x ≤ hi)
    (hc : checkValV2 (.scalar ⟨w, false, BitVec.ofNat 128
      (Nat.mod x (Anneal.MirWp.intWidthModulus w))⟩) (.int w false) = true) :
    AVOk W B tys ls (.int w false) (fitRange w lo hi) (.scalar ⟨w, false,
      BitVec.ofNat 128 (Nat.mod x (Anneal.MirWp.intWidthModulus w))⟩) := by
  unfold fitRange
  induction hb : Nat.blt hi (Anneal.MirWp.intWidthModulus w) with
  | false => exact valOk_of_copyData B W rfl hc
  | true =>
    have hLt : x < Anneal.MirWp.intWidthModulus w :=
      Nat.lt_of_le_of_lt h2 ((nat_blt_iff _ _).mp hb)
    have hMod : Nat.mod x (Anneal.MirWp.intWidthModulus w) = x :=
      Nat.mod_eq_of_lt hLt
    rw [hMod] at hc
    rw [hMod]
    have hBits : (BitVec.ofNat 128 x).toNat = x := Nat.mod_eq_of_lt
      (Nat.lt_of_lt_of_le hLt (Anneal.MirWp.intWidthModulus_le_pow_128 w))
    exact ⟨w, _, rfl, rfl, hc, by rw [hBits]; exact h1,
      by rw [hBits]; exact h2⟩

/-- `arithAV` describes the result. -/
theorem arithAV_ok {op : BinOp} {w : IntWidth} {b1 b2 : BitVec 128}
    {al ar : AV} {v : Val} (h1 : truncateBits w b1 = b1)
    (h2 : truncateBits w b2 = b2) (hl : al.lo ≤ b1.toNat ∧ b1.toNat ≤ al.hi)
    (hr : ar.lo ≤ b2.toNat ∧ b2.toNat ≤ ar.hi)
    (hv : evalBinOp op (.scalar ⟨w, false, b1⟩) (.scalar ⟨w, false, b2⟩) =
      .ok v) (hc : checkValV2 v (.int w false) = true) :
    AVOk W B tys ls (.int w false) (arithAV op w al ar) v := by
  have hLt : ∀ {b : BitVec 128}, truncateBits w b = b →
      b.toNat < Anneal.MirWp.intWidthModulus w := by
    intro b hb
    rw [← hb, Anneal.MirWp.toNat_truncateBits]
    exact Nat.mod_lt _ (Anneal.MirWp.intWidth_modulus_pos w)
  induction op with
  | add =>
    rw [Anneal.MirWp.evalBinOp_add_unsigned_eq w (hLt h1) (hLt h2)] at hv
    injection hv with hv
    subst hv
    exact fitRange_ok (Nat.add_le_add hl.1 hr.1) (Nat.add_le_add hl.2 hr.2) hc
  | mul =>
    rw [Anneal.MirWp.evalBinOp_mul_unsigned_eq w (hLt h1) (hLt h2)] at hv
    injection hv with hv
    subst hv
    exact fitRange_ok (Nat.mul_le_mul hl.1 hr.1) (Nat.mul_le_mul hl.2 hr.2) hc
  | sub =>
    unfold arithAV
    dsimp only
    induction hb : Nat.ble ar.hi al.lo with
    | false => exact valOk_of_copyData B W rfl hc
    | true =>
      have hLe : b2.toNat ≤ b1.toNat := Nat.le_trans hr.2
        (Nat.le_trans ((nat_ble_iff _ _).mp hb) hl.1)
      rw [Anneal.MirWp.evalBinOp_sub_unsigned_eq w (hLt h1) (hLt h2)] at hv
      injection hv with hv
      subst hv
      have hWrap : Nat.mod (b1.toNat + (Anneal.MirWp.intWidthModulus w -
          b2.toNat)) (Anneal.MirWp.intWidthModulus w) =
            Nat.mod (b1.toNat - b2.toNat) (Anneal.MirWp.intWidthModulus w) := by
        have hEq : b1.toNat + (Anneal.MirWp.intWidthModulus w - b2.toNat) =
            b1.toNat - b2.toNat + Anneal.MirWp.intWidthModulus w :=
          (congrArg (· + (Anneal.MirWp.intWidthModulus w - b2.toNat))
            (Nat.sub_add_cancel hLe).symm).trans
          ((Nat.add_assoc _ _ _).trans (congrArg (b1.toNat - b2.toNat + ·)
            (Nat.add_sub_of_le (Nat.le_of_lt (hLt h2)))))
        rw [hEq]
        exact Nat.add_mod_right _ _
      rw [hWrap] at hc
      rw [hWrap]
      exact fitRange_ok
        (Nat.le_trans (Nat.sub_le_sub_right hl.1 _)
          (Nat.sub_le_sub_left hr.2 _))
        (Nat.le_trans (Nat.sub_le_sub_right hl.2 _)
          (Nat.sub_le_sub_left hr.1 _))
        hc
  | _ => exact valOk_of_copyData B W rfl hc

theorem absBinop_ok (hSup : LocalsSupported tys)
    (h : FrameOk W B tys st ls m) {vt : List VTableDesc} {op : BinOp}
    {lhs rhs : Operand} {ty : MirTy} {a : AV} {st' : List AS}
    (ha : absBinop tys st op lhs rhs = some (ty, a, st')) :
    RvalOk W B tys vt ls m ty (.binaryOp op lhs rhs) a st' := by
  unfold absBinop at ha
  induction h1 : absOperand tys st lhs with
  | none => rw [h1] at ha; injection ha
  | some r =>
    exact match r, h1 with
    | (tl, al, st1), h1 => by
      rw [h1] at ha
      dsimp only at ha
      induction h2 : absOperand tys st1 rhs with
      | none => rw [h2] at ha; injection ha
      | some q =>
        exact match q, h2 with
        | (tr, ar, st2), h2 => by
          rw [h2] at ha
          dsimp only at ha
          exact match absOperand_ok hSup h h1 with
          | ⟨vl, ls1, hel, hF1, hAl, _⟩ => by
            exact match absOperand_ok hSup hF1 h2 with
            | ⟨vr, ls2, her, hF2, hAr, hT⟩ => by
              have hEval : ∀ {v : Val}, op ≠ .offset →
                  isPrimitiveReadableTy tl = true →
                  isPrimitiveReadableTy tr = true →
                  evalBinOp op vl vr = .ok v →
                  evalRvalueV2 tys ls m ty (.binaryOp op lhs rhs) vt =
                    .ok (v, ls2, m) := by
                intro v hop hpl hpr hv
                have hPl : evalPrimitiveOperandV2 tys ls m lhs =
                    .ok (vl, ls1, m) := by
                  unfold evalPrimitiveOperandV2
                  rw [hel]
                  dsimp only
                  rw [hpl]
                  rfl
                have hPr : evalPrimitiveOperandV2 tys ls1 m rhs =
                    .ok (vr, ls2, m) := by
                  unfold evalPrimitiveOperandV2
                  rw [her]
                  dsimp only
                  rw [hpr]
                  rfl
                have hE : evalRvalueV2 tys ls m ty (.binaryOp op lhs rhs) vt =
                    match evalPrimitiveOperandV2 tys ls m lhs with
                    | .ok (lVal, locals1, mem1) =>
                      match evalPrimitiveOperandV2 tys locals1 mem1 rhs with
                      | .error k => .error k
                      | .ok (rVal, locals2, mem2) =>
                        match evalBinOp op lVal rVal with
                        | .error k => .error k
                        | .ok res => .ok (res, locals2, mem2)
                    | .error .unsupported =>
                      match evalFloatBinOpRvalueV2 tys ls m ty op lhs rhs with
                      | .ok res => .ok res
                      | .error .unsupported =>
                        evalFnPtrCmpRvalueV2 tys ls m ty op lhs rhs
                      | .error k => .error k
                    | .error k => .error k := by
                  induction op <;> first | rfl | exact absurd rfl hop
                rw [hE, hPl]
                dsimp only
                rw [hPr]
                dsimp only
                rw [hv]
              induction h3 : binTy op tl tr with
              | none =>
                rw [h3] at ha
                dsimp only at ha
                induction h4 : isSafeDiv op tl tr ar with
                | false => rw [h4] at ha; injection ha
                | true =>
                  rw [h4] at ha
                  injection ha with ha
                  injection ha with h5 h6
                  injection h6 with h6 h7
                  subst h5
                  subst h6
                  subst h7
                  have hInv : (op = .div ∨ op = .rem) ∧
                      ∃ w, tl = .int w false ∧ tr = .int w false ∧
                        0 < ar.lo := by
                    unfold isSafeDiv at h4
                    induction hA : asInt tl with
                    | none => rw [hA] at h4; induction op <;> injection h4
                    | some p =>
                      exact match p, hA with
                      | (w, true), hA => by rw [hA] at h4; cases op <;> cases h4
                      | (w, false), hA => by
                        rw [hA] at h4
                        have hG : (op = .div ∨ op = .rem) ∧
                            (sameInt tl tr && Nat.blt 0 ar.lo) = true := by
                          induction op with
                          | div => exact ⟨.inl rfl, h4⟩
                          | rem => exact ⟨.inr rfl, h4⟩
                          | _ => injection h4
                        exact match sameInt_inv (bool_and_left hG.2) with
                        | ⟨w', s', hl', hr'⟩ => by
                          have hA' := asInt_eq hA
                          rw [hl'] at hA'
                          injection hA' with hw hs
                          subst hw
                          subst hs
                          exact ⟨hG.1, w', hl', hr',
                            (nat_blt_iff _ _).mp (bool_and_right hG.2)⟩
                  exact match hInv with
                  | ⟨ho, w, htl, htr, hpos⟩ => by
                    subst htl
                    subst htr
                    exact match int_check_inv hAl.check, int_check_inv
                          hAr.check with
                    | ⟨b1, hv1, hw1⟩, ⟨b2, hv2, hw2⟩ => by
                      subst hv1
                      subst hv2
                      have hp : 0 < b2.toNat :=
                        Nat.lt_of_lt_of_le hpos hAr.interval.1
                      have hop : op ≠ .offset := fun he => by
                        subst he
                        induction ho with
                        | inl h => injection h
                        | inr h => injection h
                      exact match divRem_ok (b1 := b1) ho hw2 hp with
                      | ⟨v, hv, hc⟩ => by
                        exact ⟨v, ls2, m, hEval hop rfl rfl hv, hF2,
                          valOk_of_copyData B W rfl hc⟩
              | some t =>
                rw [h3] at ha
                injection ha with ha
                injection ha with h5 h6
                injection h6 with h6 h7
                subst h5
                subst h6
                subst h7
                exact match binop_ok h3 hAl.check hAr.check with
                | ⟨v, hv, hc⟩ => by
                  have hPS := binTy_scalar h3
                  have hop : op ≠ .offset := fun he => by
                    subst he
                    injection h3
                  refine ⟨v, ls2, m, hEval hop (isPrim_scalar hPS.1)
                    (isPrim_scalar hPS.2.1) hv, hF2, ?_⟩
                  have hAny : AVOk W B tys ls2 t .any v :=
                    valOk_scalar hPS.2.2.1 hc
                  unfold binAV
                  induction hCmp : isCompare op with
                  | true =>
                    exact absTest_ok hSup h h3 hel hAl hAr hT hv hAny
                  | false =>
                    change AVOk W B tys ls2 t (match asInt tl with
                      | some (w, false) => arithAV op w al ar
                      | _ => .any) v
                    induction hi : asInt tl with
                    | none => exact hAny
                    | some p =>
                      exact match p, hi with
                      | (_, true), _ => hAny
                      | (w, false), hi => by
                        have htl := asInt_eq hi
                        subst htl
                        exact match binTy_cases h3 with
                        | .inr (.inl hB) => by injection hB.1
                        | .inr (.inr ⟨ho, _⟩) => by
                          induction ho with
                          | inl ho => subst ho; exact hAny
                          | inr ho => subst ho; exact hAny
                        | .inl hI => by
                          exact match sameInt_inv hI with
                          | ⟨w', s', h4, h5⟩ => by
                            injection h4 with h4 h6
                            subst h4
                            subst h6
                            subst h5
                            have ht : t = .int w false := by
                              induction binTy_sameInt h3 with
                              | inl hc =>
                                have hC : isCompare op = true :=
                                  match hc.1 with
                                  | .inl h => by subst h; rfl
                                  | .inr (.inl h) => by subst h; rfl
                                  | .inr (.inr (.inl h)) => by subst h; rfl
                                  | .inr (.inr (.inr (.inl h))) => by
                                    subst h; rfl
                                  | .inr (.inr (.inr (.inr (.inl h)))) => by
                                    subst h; rfl
                                  | .inr (.inr (.inr (.inr (.inr h)))) => by
                                    subst h; rfl
                                rw [hCmp] at hC
                                injection hC
                              | inr hr =>
                                exact match hr with
                                | .inl h => h.2
                                | .inr (.inl h) => h.2
                                | .inr (.inr h) => h.2
                            subst ht
                            exact match int_check_inv hAl.check,
                              int_check_inv hAr.check with
                            | ⟨b1, hv1, hw1⟩, ⟨b2, hv2, hw2⟩ => by
                              subst hv1
                              subst hv2
                              exact arithAV_ok hw1 hw2 hAl.interval
                                hAr.interval hv hc

/-! ## Unary operations -/

/-- Description of the negation of a boolean. -/
@[expose] def AV.negate : AV → AV
  | .bool b => .bool (!b)
  | .test k tlo thi flo fhi => .test k flo fhi tlo thi
  | _ => .any

/-- Type and description of `!op`, and the frame after it. -/
@[expose] noncomputable def absNot (tys : List MirTy) (st : List AS)
    (opnd : Operand) : Option (MirTy × AV × List AS) :=
  match absOperand tys st opnd with
  | none => none
  | some (ty, a, st1) =>
    if isBoolTy ty then some (ty, a.negate, st1)
    else if (asInt ty).isSome then some (ty, .any, st1) else none

theorem evalPrimitive_ok {op : Operand} {ty : MirTy} {v : Val}
    {ls1 : List LocalSlot}
    (h : evalOperandToSlotV2 tys ls m op = .ok (ty, some v, ls1, m))
    (hp : isPrimitiveReadableTy ty = true) :
    evalPrimitiveOperandV2 tys ls m op = .ok (v, ls1, m) := by
  unfold evalPrimitiveOperandV2
  rw [h]
  dsimp only
  rw [hp]
  rfl

theorem absNot_ok (hSup : LocalsSupported tys)
    (h : FrameOk W B tys st ls m) {vt : List VTableDesc} {opnd : Operand}
    {ty : MirTy} {a : AV} {st' : List AS}
    (ha : absNot tys st opnd = some (ty, a, st')) :
    RvalOk W B tys vt ls m ty (.unaryOp .not opnd) a st' := by
  unfold absNot at ha
  induction h1 : absOperand tys st opnd with
  | none => rw [h1] at ha; injection ha
  | some r =>
    exact match r, h1 with
    | (t, a1, st1), h1 => by
      rw [h1] at ha
      dsimp only at ha
      exact match absOperand_ok hSup h h1 with
      | ⟨v, ls1, he, hF, hAV, _⟩ => by
        have hE : ∀ {u : Val}, isPrimitiveReadableTy t = true →
            evalUnOp .not v = .ok u →
            evalRvalueV2 tys ls m ty (.unaryOp .not opnd) vt =
              .ok (u, ls1, m) := by
          intro u hp hu
          unfold evalRvalueV2
          dsimp only
          rw [evalPrimitive_ok he hp]
          dsimp only
          rw [hu]
        induction hb : isBoolTy t with
        | true =>
          rw [hb] at ha
          injection ha with ha
          injection ha with h2 h3
          injection h3 with h3 h4
          subst h2
          subst h3
          subst h4
          have ht := isBoolTy_eq hb
          subst ht
          exact match bool_check_inv hAV.check with
          | ⟨b, hv⟩ => by
            subst hv
            refine ⟨.bool (!b), ls1, m, hE rfl rfl, hF, ?_⟩
            have hAny : AVOk W B tys ls1 .bool .any (.bool (!b)) :=
              .plain rfl rfl
            induction a1 with
            | bool b' =>
              exact match hAV with
              | ⟨_, hv⟩ => by
                injection hv with hv
                subst hv
                exact ⟨rfl, rfl⟩
            | test k tlo thi flo fhi =>
              exact match hAV with
              | ⟨_, b', w, bits, hv, ht, hl, h5, h6⟩ => by
                injection hv with hv
                subst hv
                refine ⟨rfl, !b, w, bits, rfl, ht, hl, fun hn => ?_,
                  fun hn => ?_⟩
                · refine h6 ?_
                  induction b with
                  | true => injection hn
                  | false => rfl
                · refine h5 ?_
                  induction b with
                  | true => rfl
                  | false => injection hn
            | _ => exact hAny
        | false =>
          rw [hb] at ha
          induction hi : (asInt t).isSome with
          | false => rw [hi] at ha; injection ha
          | true =>
            rw [hi] at ha
            injection ha with ha
            injection ha with h2 h3
            injection h3 with h3 h4
            subst h2
            subst h3
            subst h4
            exact match isSome_inv hi with
            | ⟨w, s, ht⟩ => by
              subst ht
              exact match int_check_inv hAV.check with
              | ⟨bits, hv, _⟩ => by
                subst hv
                exact match Anneal.MirWp.truncateScalar_ok w s
                    (intNot (decodeScalar ⟨w, s, bits⟩)) with
                | ⟨sv, lossy, h5, h6, h7, h8⟩ => by
                  refine ⟨.scalar sv, ls1, m, hE rfl ?_, hF,
                    valOk_of_copyData B W rfl (checkValV2_int h6 h7 h8)⟩
                  unfold evalUnOp
                  dsimp only
                  rw [h5]

/-! ## Integer casts -/

/-- Description of an integer after a cast from `src` to `dst`. The range
survives when every value in it fits. A wider type has room for every value of
`src`. -/
@[expose] noncomputable def castAV (src dst : MirTy) (a : AV) : AV :=
  match asInt src, asInt dst with
  | some (w, false), some (w', false) =>
    match a with
    | .range lo hi =>
      if Nat.blt hi (Anneal.MirWp.intWidthModulus w') then .range lo hi
      else .any
    | _ =>
      if Nat.blt (Anneal.MirWp.intWidthModulus w)
          (Anneal.MirWp.intWidthModulus w') then
        .range 0 (Anneal.MirWp.intWidthModulus w - 1)
      else .any
  | _, _ => .any

/-- `castAV` describes the result of a cast. -/
theorem castAV_ok {w1 w : IntWidth} {s1 : Bool} (s : Bool) {a : AV} {v : Val}
    (hAV : AVOk W B tys ls (.int w1 s1) a v) :
    ∃ v', evalIntToIntCast v (.int w s) = .ok v' ∧
      AVOk W B tys ls (.int w s) (castAV (.int w1 s1) (.int w s) a) v' := by
  exact match int_check_inv hAV.check with
  | ⟨bits, hv, hw⟩ => by
    subst hv
    have hAny : ∀ (x : BitVec 128), AVOk W B tys ls (.int w s)
        .any (.scalar ⟨w, s, truncateBits w x⟩) := fun x =>
      valOk_of_copyData B W rfl (check_trunc w s x)
    have hE : ∀ {b : Nat}, intLikeBits (.scalar ⟨w1, s1, bits⟩) = some b →
        evalIntToIntCast (.scalar ⟨w1, s1, bits⟩) (.int w s) =
          .ok (.scalar ⟨w, s, truncateBits w (BitVec.ofNat 128 b)⟩) := by
      intro b hb
      unfold evalIntToIntCast
      rw [hb]
    induction s1 with
    | true => exact ⟨_, hE rfl, hAny _⟩
    | false =>
      refine ⟨_, hE rfl, ?_⟩
      induction s with
      | true => exact hAny _
      | false =>
        have hFit : ∀ {lo hi : Nat}, lo ≤ bits.toNat → bits.toNat ≤ hi →
            AVOk W B tys ls (.int w false)
              (if Nat.blt hi (Anneal.MirWp.intWidthModulus w)
                then .range lo hi else .any)
              (.scalar ⟨w, false, truncateBits w (BitVec.ofNat 128
                (truncateBits w1 bits).toNat)⟩) := by
          intro lo hi h1 h2
          induction hB : Nat.blt hi (Anneal.MirWp.intWidthModulus w) with
          | false => exact hAny _
          | true =>
            have hLt : bits.toNat < Anneal.MirWp.intWidthModulus w :=
              Nat.lt_of_le_of_lt h2 ((nat_blt_iff _ _).mp hB)
            have hBits : (truncateBits w (BitVec.ofNat 128
                (truncateBits w1 bits).toNat)).toNat = bits.toNat := by
              rw [hw, truncateBits_ofNat_of_lt w hLt]
              exact Nat.mod_eq_of_lt bits.isLt
            refine ⟨w, _, rfl, rfl, check_trunc w false _, ?_, ?_⟩
            · rw [hBits]; exact h1
            · rw [hBits]; exact h2
        induction a with
        | range lo hi => exact hFit hAV.interval.1 hAV.interval.2
        | _ =>
          have hWide : AVOk W B tys ls (.int w false)
              (if Nat.blt (Anneal.MirWp.intWidthModulus w1)
                  (Anneal.MirWp.intWidthModulus w) then
                .range 0 (Anneal.MirWp.intWidthModulus w1 - 1)
              else .any)
              (.scalar ⟨w, false, truncateBits w (BitVec.ofNat 128
                (truncateBits w1 bits).toNat)⟩) := by
            have hLt : bits.toNat < Anneal.MirWp.intWidthModulus w1 := by
              rw [← hw, Anneal.MirWp.toNat_truncateBits]
              exact Nat.mod_lt _ (Anneal.MirWp.intWidth_modulus_pos w1)
            induction hB : Nat.blt (Anneal.MirWp.intWidthModulus w1)
                (Anneal.MirWp.intWidthModulus w) with
            | false => exact hAny _
            | true =>
              have hR := hFit (Nat.zero_le _) (Nat.le_sub_one_of_lt hLt)
              rw [nat_blt_true (Nat.lt_of_le_of_lt (Nat.sub_le _ 1)
                ((nat_blt_iff _ _).mp hB))] at hR
              exact hR
          exact hWide

/-- Description of `opnd as castTy`, and the frame after it. -/
@[expose] noncomputable def absCast (tys : List MirTy) (st : List AS)
    (opnd : Operand) (castTy : MirTy) : Option (AV × List AS) :=
  match absOperand tys st opnd with
  | none => none
  | some (ty, a, st1) =>
    if ((asInt ty).isSome || isBoolTy ty) && (asInt castTy).isSome then
      some (castAV ty castTy a, st1)
    else none

theorem absCast_ok (hSup : LocalsSupported tys)
    (h : FrameOk W B tys st ls m) {vt : List VTableDesc} {opnd : Operand}
    {castTy : MirTy} {a : AV} {st' : List AS}
    (ha : absCast tys st opnd castTy = some (a, st')) :
    RvalOk W B tys vt ls m castTy (.cast .intToInt opnd castTy) a st' := by
  unfold absCast at ha
  induction h1 : absOperand tys st opnd with
  | none => rw [h1] at ha; injection ha
  | some r =>
    exact match r, h1 with
    | (t, a1, st1), h1 => by
      rw [h1] at ha
      dsimp only at ha
      exact match absOperand_ok hSup h h1 with
      | ⟨v, ls1, he, hF, hAV, _⟩ => by
        induction hg : (((asInt t).isSome || isBoolTy t) &&
            (asInt castTy).isSome) with
        | false => rw [hg] at ha; injection ha
        | true =>
          rw [hg] at ha
          injection ha with ha
          injection ha with h2 h3
          subst h2
          subst h3
          exact match isSome_inv (bool_and_right hg) with
          | ⟨w, s, hc⟩ => by
            subst hc
            have hE : ∀ {v' : Val}, isIntLikeTy t = true →
                evalIntToIntCast v (.int w s) = .ok v' →
                evalRvalueV2 tys ls m (.int w s)
                  (.cast .intToInt opnd (.int w s)) vt =
                  .ok (v', ls1, m) := by
              intro v' hl hCast
              have hSame : MirTy.beq (.int w s) (.int w s) = true :=
                mirTy_beq_refl _
              unfold evalRvalueV2
              dsimp only
              rw [he]
              dsimp only
              rw [hl, hSame, hCast]
              rfl
            induction (bool_or_eq_true_iff _ _).mp (bool_and_left hg) with
            | inr hb =>
              have ht := isBoolTy_eq hb
              subst ht
              exact match bool_check_inv hAV.check with
              | ⟨b, hv⟩ => by
                subst hv
                refine ⟨_, ls1, m, hE rfl rfl, hF, ?_⟩
                have hAny : castAV .bool (.int w s) a1 = .any := by
                  induction a1 <;> rfl
                rw [hAny]
                exact valOk_of_copyData B W rfl (check_trunc w s _)
            | inl hi =>
              exact match isSome_inv hi with
              | ⟨w1, s1, ht⟩ => by
                subst ht
                exact match castAV_ok s hAV with
                | ⟨v', hC, hA⟩ => ⟨v', ls1, m, hE rfl hC, hF, hA⟩

end

end Anneal.AutoV2
