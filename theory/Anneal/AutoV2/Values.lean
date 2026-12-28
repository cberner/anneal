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

public section

/-!
# Valid values (`Anneal.AutoV2.Values`)

`ValOk m W ty v` states that `v` is a valid value of type `ty` whose references
point into `m`. It implies the checks that the semantics repeats
(`ValOk.check`, `ValOk.refsValid`) and survives evolution of memory
(`ValOk.ext`).
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- `p` and `len` form a valid slice of integers of width `w`. -/
@[expose] def SliceTo (m : MemoryState) (W : WriteSet) (mu : Bool)
    (w : IntWidth) (p : PtrVal) (len : UInt64) : Prop :=
  p.width = .isize ∧ len.toNat * (intLayout w).size < isizeMaxBytes ∧
  ((p.allocId = none ∧ len.toNat = 0 ∧ p.offsetBytes.toNat ≠ 0 ∧
      alignedTo p.offsetBytes.toNat (intLayout w).alignLog2 = true) ∨
    ∃ aid a, p.allocId = some aid ∧ look m aid = some a ∧ a.live = true ∧
      (mu = true → 0 < len.toNat → a.mutability = .mut) ∧
      isAligned a p.offsetBytes.toNat (intLayout w).alignLog2 = true ∧
      p.offsetBytes.toNat + len.toNat * (intLayout w).size ≤
        a.bytes.length ∧
      (∀ i, i < len.toNat * (intLayout w).size →
        InitAt a.bytes (p.offsetBytes.toNat + i)) ∧
      (mu = true → ∀ i, i < len.toNat * (intLayout w).size →
        W aid (p.offsetBytes.toNat + i)))

/-- Types whose values carry no reference and own no memory. The checker relies
only on `checkValV2` for them. -/
@[expose] noncomputable def isPlainTy : MirTy → Bool
  | .bool | .int _ _ | .unit | .char | .ordering => true
  | .array (.int _ _) _ => true
  | .range (.int .isize false) => true
  | .rangeTo (.int .isize false) | .rangeFrom (.int .isize false) => true
  | .adtEnum _ _ => true
  | _ => false

/-- `v` is a valid reference to a value of type `pt` in `m`. -/
@[expose] def RefOk (m : MemoryState) (W : WriteSet) (mu : Mutability)
    (pt : MirTy) : Val → Prop
  | .slicePtr p len => ∃ w s, pt = .slice (.int w s) ∧
      SliceTo m W (Mutability.beq mu .mut) w p len
  | .ptr p => p.width = .isize ∧ ∃ aid, p.allocId = some aid ∧
      PointsTo m W (Mutability.beq mu .mut) pt aid p.offsetBytes.toNat
  | _ => False

mutual
  /-- A valid value of type `ty`, whose references point into `m`. -/
  inductive ValOk (m : MemoryState) (W : WriteSet) : MirTy → Val → Prop
    | ref {mu : Mutability} {pt : MirTy} {v : Val} (h : RefOk m W mu pt v) :
      ValOk m W (.ref mu pt) v
    | ofStruct {l : StructLayout} {fs : List MirTy} {vs : List Val}
      (h : FieldsOk m W fs vs) : ValOk m W (.struct_ l fs) (.tuple vs)
    | ofTuple {fs : List MirTy} {vs : List Val} (h : FieldsOk m W fs vs) :
      ValOk m W (.tuple fs) (.tuple vs)
    | ofNone {ty : MirTy} : ValOk m W (.option ty) (.optionVal none)
    | ofSome {ty : MirTy} {v : Val} (h : ValOk m W ty v) :
      ValOk m W (.option ty) (.optionVal (some v))
    | plain {ty : MirTy} {v : Val} (ht : isPlainTy ty = true)
      (hv : checkValV2 v ty = true) : ValOk m W ty v

  /-- `ValOk` for each element. `ValsOk` states the same as a function. -/
  inductive FieldsOk (m : MemoryState) (W : WriteSet) :
      List MirTy → List Val → Prop
    | nil : FieldsOk m W [] []
    | cons {ty : MirTy} {tys : List MirTy} {v : Val} {vs : List Val}
      (h : ValOk m W ty v) (hs : FieldsOk m W tys vs) :
      FieldsOk m W (ty :: tys) (v :: vs)
end

/-- `ValOk` for each element. -/
@[expose] def ValsOk (m : MemoryState) (W : WriteSet) :
    List MirTy → List Val → Prop
  | [], [] => True
  | ty :: tys, v :: vs => ValOk m W ty v ∧ ValsOk m W tys vs
  | _, _ => False

theorem FieldsOk.vals {m : MemoryState} {W : WriteSet} :
    ∀ {tys : List MirTy} {vs : List Val}, FieldsOk m W tys vs →
      ValsOk m W tys vs
  | [], [], _ => trivial
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | _ :: _, _ :: _, .cons h hs => ⟨h, hs.vals⟩

theorem ValsOk.fields {m : MemoryState} {W : WriteSet} :
    ∀ {tys : List MirTy} {vs : List Val}, ValsOk m W tys vs →
      FieldsOk m W tys vs
  | [], [], _ => .nil
  | [], _ :: _, h => absurd h id
  | _ :: _, [], h => absurd h id
  | _ :: tys, _ :: vs, h =>
    .cons h.1 (ValsOk.fields (tys := tys) (vs := vs) h.2)

section
variable {m : MemoryState} {W : WriteSet} {v : Val}

theorem ValOk.struct_ {l : StructLayout} {fs : List MirTy} {vs : List Val}
    (h : ValsOk m W fs vs) : ValOk m W (.struct_ l fs) (.tuple vs) :=
  .ofStruct h.fields

theorem ValOk.tuple {fs : List MirTy} {vs : List Val}
    (h : ValsOk m W fs vs) : ValOk m W (.tuple fs) (.tuple vs) :=
  .ofTuple h.fields

theorem ValOk.struct_inv {l : StructLayout} {fs : List MirTy}
    (h : ValOk m W (.struct_ l fs) v) :
    ∃ vs, v = .tuple vs ∧ ValsOk m W fs vs := by
  cases h with
  | ofStruct h => exact ⟨_, rfl, h.vals⟩
  | plain ht _ => injection ht

theorem ValOk.tuple_inv {fs : List MirTy} (h : ValOk m W (.tuple fs) v) :
    ∃ vs, v = .tuple vs ∧ ValsOk m W fs vs := by
  cases h with
  | ofTuple h => exact ⟨_, rfl, h.vals⟩
  | plain ht _ => injection ht

theorem ValOk.option_inv {ty : MirTy} (h : ValOk m W (.option ty) v) :
    v = .optionVal none ∨ ∃ x, v = .optionVal (some x) ∧ ValOk m W ty x := by
  cases h with
  | ofNone => exact .inl rfl
  | ofSome h => exact .inr ⟨_, rfl, h⟩
  | plain ht _ => injection ht

theorem ValOk.refOk {mu : Mutability} {pt : MirTy}
    (h : ValOk m W (.ref mu pt) v) : RefOk m W mu pt v := by
  cases h with
  | ref h => exact h
  | plain ht _ => injection ht

/-- Types that are not a reference, a struct, a tuple, or an `Option`. -/
@[expose] def isLeafTy : MirTy → Bool
  | .ref _ _ | .struct_ _ _ | .tuple _ | .option _ => false
  | _ => true

theorem ValOk.leaf {ty : MirTy} (h : ValOk m W ty v)
    (ht : isLeafTy ty = true) :
    isPlainTy ty = true ∧ checkValV2 v ty = true := by
  cases h with
  | plain h1 h2 => exact ⟨h1, h2⟩
  | _ => injection ht

end

/-! ## Slices -/

/-- `SliceTo` implies the raw slice check. -/
theorem SliceTo.rawCheck {m : MemoryState} {W : WriteSet} {mu : Bool}
    {w : IntWidth} {p : PtrVal} {len : UInt64} (h : SliceTo m W mu w p len) :
    sliceFromRawPartsCheck m mu (intLayout w).size (intLayout w).alignLog2 p
      len = .ok (.slicePtr p len) := by
  exact match h with
  | ⟨_, hb, hor⟩ => by
    unfold sliceFromRawPartsCheck sliceRefRawCheck
    dsimp only
    rw [nat_blt_true hb]
    induction hor with
    | inl hn =>
      exact match hn with
      | ⟨hp, hz, ho, hal⟩ => by
        rw [hp, hz, Nat.zero_mul]
        dsimp only
        have h1 : Nat.beq p.offsetBytes.toNat 0 = false := by
          cases hc : Nat.beq p.offsetBytes.toNat 0 with
          | false => rfl
          | true => exact absurd (nat_eq_of_beq hc) ho
        have h2 : Nat.beq (Nat.mod p.offsetBytes.toNat
            (Nat.pow 2 (intLayout w).alignLog2)) 0 = true := hal
        rw [h1, h2]
        rfl
    | inr hs =>
      exact match hs with
      | ⟨aid, a, hp, ha, hl, hm, hal, hB, hi, _⟩ => by
        rw [hp]
        dsimp only
        have ha' : findAllocation aid m.allocations = some a := ha
        have hIB : isInBounds a p.offsetBytes.toNat
            (len.toNat * (intLayout w).size) = true := nat_ble_true hB
        have hInit := (isSliceAllInit_window_iff a.bytes hB).mpr hi
        rw [ha']
        dsimp only
        rw [hl, hIB, hal]
        have hG : (mu && Nat.blt 0 (len.toNat * (intLayout w).size) &&
            !Mutability.beq a.mutability .mut) = false := by
          cases hz : Nat.blt 0 (len.toNat * (intLayout w).size) with
          | false => cases mu <;> rfl
          | true =>
            rw [and_true_and]
            refine guard_of_mut (fun hmu => hm hmu ?_)
            have := (nat_blt_iff _ _).mp hz
            cases hn : len.toNat with
            | zero => rw [hn, Nat.zero_mul] at this; cases this
            | succ n => exact Nat.succ_pos n
        rw [hG]
        change (if !isSliceAllInit ((a.bytes.drop p.offsetBytes.toNat).take
          (len.toNat * (intLayout w).size)) then Except.error _
          else Except.ok _) = _
        rw [hInit]
        rfl

theorem SliceTo.refValid {m : MemoryState} {W : WriteSet} {rm : Mutability}
    {w : IntWidth} {p : PtrVal} {len : UInt64} (s : Bool)
    (h : SliceTo m W (Mutability.beq rm .mut) w p len) :
    refValidInMem m rm (.slice (.int w s)) (.slicePtr p len) = .ok () := by
  have hBody : refValidInMem m rm (.slice (.int w s)) (.slicePtr p len) =
      match sliceFromRawPartsCheck m (Mutability.beq rm .mut)
          (intLayout w).size (intLayout w).alignLog2 p len with
      | .error k => .error k
      | .ok _ => .ok () := rfl
  rw [hBody, h.rawCheck]

theorem SliceTo.ext {W : WriteSet} {B m : MemoryState} {mu : Bool}
    {w : IntWidth} {p : PtrVal} {len : UInt64} (hExt : MemExt W B m)
    (h : SliceTo B W mu w p len) : SliceTo m W mu w p len := by
  exact match h with
  | ⟨hw, hb, hor⟩ => by
    refine ⟨hw, hb, ?_⟩
    induction hor with
    | inl hn => exact .inl hn
    | inr hs =>
      exact match hs with
      | ⟨aid, a, hp, ha, hl, hm, hal, hIn, hi, hW⟩ => by
        exact match hExt.keep aid a ha with
        | ⟨b, hb', hab⟩ => by
          refine .inr ⟨aid, b, hp, hb', hab.live.trans hl,
            fun h1 h2 => hab.mutab.trans (hm h1 h2), ?_, ?_,
            fun i hlt => hab.init (hi i hlt), hW⟩
          · rw [isAligned_congr hab.align]
            exact hal
          · rw [hab.len]
            exact hIn

theorem SliceTo.shared {m : MemoryState} {W : WriteSet} {mu : Bool}
    {w : IntWidth} {p : PtrVal} {len : UInt64} (h : SliceTo m W mu w p len) :
    SliceTo m W false w p len := by
  exact match h with
  | ⟨hw, hb, hor⟩ => by
    refine ⟨hw, hb, ?_⟩
    induction hor with
    | inl hn => exact .inl hn
    | inr hs =>
      exact match hs with
      | ⟨aid, a, hp, ha, hl, _, hal, hIn, hi, _⟩ => by
        exact .inr ⟨aid, a, hp, ha, hl, (fun h => by injection h), hal, hIn, hi,
          (fun h => by injection h)⟩

/-- The slice check of the semantics, with an access bound, gives
`SliceTo`. -/
theorem sliceTo_of_refValid {m : MemoryState} {W : WriteSet} {rm : Mutability}
    {w : IntWidth} {s : Bool} {p : PtrVal} {len : UInt64}
    (hw : p.width = .isize)
    (h : refValidInMem m rm (.slice (.int w s)) (.slicePtr p len) = .ok ())
    (hAcc : Mutability.beq rm .mut = true → ∀ aid, p.allocId = some aid →
      ∀ i, i < len.toNat * (intLayout w).size →
        W aid (p.offsetBytes.toNat + i)) :
    SliceTo m W (Mutability.beq rm .mut) w p len := by
  have hBody : refValidInMem m rm (.slice (.int w s)) (.slicePtr p len) =
      match sliceFromRawPartsCheck m (Mutability.beq rm .mut)
          (intLayout w).size (intLayout w).alignLog2 p len with
      | .error k => .error k
      | .ok _ => .ok () := rfl
  rw [hBody] at h
  unfold sliceFromRawPartsCheck sliceRefRawCheck at h
  dsimp only at h
  cases h1 : Nat.blt (len.toNat * (intLayout w).size) isizeMaxBytes with
  | false => rw [h1] at h; injection h
  | true =>
    rw [h1] at h
    refine ⟨hw, (nat_blt_iff _ _).mp h1, ?_⟩
    cases hp : p.allocId with
    | none =>
      rw [hp] at h
      dsimp only at h
      cases h2 : Nat.beq p.offsetBytes.toNat 0 with
      | true => rw [h2] at h; injection h
      | false =>
        rw [h2] at h
        cases h3 : Nat.blt 0 (len.toNat * (intLayout w).size) with
        | true => rw [h3] at h; injection h
        | false =>
          rw [h3] at h
          cases h4 : Nat.beq (Nat.mod p.offsetBytes.toNat
              (Nat.pow 2 (intLayout w).alignLog2)) 0 with
          | false => rw [h4] at h; injection h
          | true =>
            refine .inl ⟨rfl, ?_, fun he => ?_, h4⟩
            · cases hl : len.toNat with
              | zero => rfl
              | succ n =>
                have := (nat_blt_false_iff _ _).mp h3
                rw [hl, Nat.succ_mul] at this
                have h5 := Nat.le_trans (Nat.le_add_left _ _) this
                exact absurd (intLayout_size_pos w) (Nat.not_lt.mpr h5)
            · rw [he] at h2
              injection h2
    | some aid =>
      rw [hp] at h
      dsimp only at h
      cases ha : findAllocation aid m.allocations with
      | none => rw [ha] at h; injection h
      | some a =>
        rw [ha] at h
        dsimp only at h
        cases h2 : a.live with
        | false => rw [h2] at h; injection h
        | true =>
          rw [h2] at h
          cases h3 : isInBounds a p.offsetBytes.toNat
              (len.toNat * (intLayout w).size) with
          | false => rw [h3] at h; injection h
          | true =>
            rw [h3] at h
            cases h4 : isAligned a p.offsetBytes.toNat
                (intLayout w).alignLog2 with
            | false => rw [h4] at h; injection h
            | true =>
              rw [h4] at h
              cases h5 : (Mutability.beq rm .mut &&
                  Nat.blt 0 (len.toNat * (intLayout w).size) &&
                  !Mutability.beq a.mutability .mut) with
              | true => rw [h5] at h; injection h
              | false =>
                rw [h5] at h
                change (match (if !isSliceAllInit ((a.bytes.drop
                    p.offsetBytes.toNat).take
                    (len.toNat * (intLayout w).size)) then
                      Except.error FaultKind.undefined
                    else Except.ok (Val.slicePtr p len)) with
                  | .error k => Except.error k
                  | .ok _ => Except.ok ()) = Except.ok () at h
                have hIn : p.offsetBytes.toNat +
                    len.toNat * (intLayout w).size ≤ a.bytes.length :=
                  (nat_ble_iff _ _).mp h3
                cases h6 : isSliceAllInit ((a.bytes.drop
                    p.offsetBytes.toNat).take
                    (len.toNat * (intLayout w).size)) with
                | false => rw [h6] at h; injection h
                | true =>
                  refine .inr ⟨aid, a, rfl, ha, h2, fun hmu hpos => ?_, h4,
                    hIn, (isSliceAllInit_window_iff _ hIn).mp h6,
                    fun hmu => hAcc hmu aid hp⟩
                  rw [nat_blt_true (Nat.mul_pos hpos (intLayout_size_pos w)),
                    and_true_and] at h5
                  exact mut_of_guard h5 hmu

/-! ## Consequences of `ValOk` -/

/-- What holds for every shape holds for a supported pointee type. -/
theorem pointee_ind {P : MirTy → Prop} {ty : MirTy}
    {q : LayoutData × List (Nat × Leaf)} (h : pointeeLeaves ty = some q)
    (hInt : ∀ w s, P (.int w s)) (hBool : P .bool) (hChar : P .char)
    (hArray : ∀ e n, P (.array e n)) (hVec : ∀ e, P (.vec e))
    (hStruct : ∀ l fs, P (.struct_ l fs)) : P ty := by
  have h2 := pointeeLeaves_shape h
  cases ty with
  | int w s => exact hInt w s
  | bool => exact hBool
  | char => exact hChar
  | array e n => exact hArray e n
  | vec e => exact hVec e
  | struct_ l fs => exact hStruct l fs
  | _ => injection h2

theorem checkValV2_thin {mu : Mutability} {ty : MirTy} {p : PtrVal}
    (hw : p.width = .isize)
    (h : ∃ lay ls, pointeeLeaves ty = some (lay, ls)) :
    checkValV2 (.ptr p) (.ref mu ty) = true := by
  exact match h with
  | ⟨lay, ls, h⟩ => by
    have hEq : checkValV2 (.ptr p) (.ref mu ty) =
        (!(MirTy.beq ty .fmtFormatter && Mutability.beq mu .shared) &&
          !isUnsizedTy ty && IntWidth.beq p.width .isize) := rfl
    rw [hEq, hw]
    exact pointee_ind (P := fun ty => (!(MirTy.beq ty .fmtFormatter &&
        Mutability.beq mu .shared) && !isUnsizedTy ty &&
        IntWidth.beq .isize .isize) = true) h (fun _ _ => rfl) rfl rfl
      (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

/-- The shapes of a valid reference. -/
theorem ValOk.ref_inv {m : MemoryState} {W : WriteSet} {mu : Mutability}
    {ty : MirTy} {v : Val} (h : ValOk m W (.ref mu ty) v) :
    (∃ w s p len, ty = .slice (.int w s) ∧ v = .slicePtr p len ∧
        SliceTo m W (Mutability.beq mu .mut) w p len) ∨
      ∃ p aid, v = .ptr p ∧ p.width = .isize ∧ p.allocId = some aid ∧
        PointsTo m W (Mutability.beq mu .mut) ty aid
          p.offsetBytes.toNat := by
  have h := h.refOk
  cases v with
  | ptr p =>
    exact match h with
    | ⟨hw, aid, hp, hP⟩ => by exact .inr ⟨p, aid, rfl, hw, hp, hP⟩
  | slicePtr p len =>
    exact match h with
    | ⟨w, s, ht, hS⟩ => by exact .inl ⟨w, s, p, len, ht, rfl, hS⟩
  | _ => cases h

theorem PointsTo.supported {m : MemoryState} {W : WriteSet} {mu : Bool}
    {ty : MirTy} {aid : AllocId} {off : Nat}
    (h : PointsTo m W mu ty aid off) :
    ∃ lay ls, pointeeLeaves ty = some (lay, ls) := by
  exact match h with
  | ⟨_, lay, ls, _, hp, _⟩ => by exact ⟨lay, ls, hp⟩

theorem ValOk.ref_check {m : MemoryState} {W : WriteSet} {mu : Mutability}
    {ty : MirTy} {v : Val} (h : ValOk m W (.ref mu ty) v) :
    checkValV2 v (.ref mu ty) = true := by
  induction h.ref_inv with
  | inl h =>
    exact match h with
    | ⟨w, s, p, len, ht, hv, hS⟩ => by
      subst ht
      subst hv
      change IntWidth.beq p.width .isize = true
      rw [hS.1]
      rfl
  | inr h =>
    exact match h with
    | ⟨p, aid, hv, hw, _, hP⟩ => by
      subst hv
      exact checkValV2_thin hw hP.supported

theorem ValOk.ref_refValid {m : MemoryState} {W : WriteSet} {mu : Mutability}
    {ty : MirTy} {v : Val} (h : ValOk m W (.ref mu ty) v) :
    refValidInMem m mu ty v = .ok () := by
  induction h.ref_inv with
  | inl h =>
    exact match h with
    | ⟨w, s, p, len, ht, hv, hS⟩ => by
      subst ht
      subst hv
      exact hS.refValid s
  | inr h =>
    exact match h with
    | ⟨p, aid, hv, hw, hp, hP⟩ => by
      subst hv
      cases p with
      | mk pa o pw =>
        dsimp only at hp
        subst hp
        exact hP.refValid pw

mutual
  /-- `ValOk` implies the type check that the semantics repeats. -/
  theorem ValOk.check {m : MemoryState} {W : WriteSet} :
      ∀ {ty : MirTy} {v : Val}, ValOk m W ty v → checkValV2 v ty = true
    | .ref mu ty, v, h => ValOk.ref_check h
    | .struct_ l fs, v, h => by
      exact match h.struct_inv with
      | ⟨vs, hv, hs⟩ => by
        subst hv
        exact ValsOk.check (tys := fs) (vs := vs) hs
    | .tuple fs, v, h => by
      exact match h.tuple_inv with
      | ⟨vs, hv, hs⟩ => by
        subst hv
        exact ValsOk.check (tys := fs) (vs := vs) hs
    | .option ty, v, h => by
      exact match h.option_inv with
      | .inl hv => by subst hv; rfl
      | .inr ⟨x, hv, hx⟩ => by
        subst hv
        exact ValOk.check (ty := ty) (v := x) hx
    | .bool, v, h | .int _ _, v, h | .unit, v, h | .never, v, h
    | .char, v, h | .ordering, v, h | .enum _, v, h | .rawPtr _ _, v, h
    | .slice _, v, h | .str, v, h | .array _ _, v, h | .vec _, v, h
    | .box _, v, h | .rangeTo _, v, h | .rangeFrom _, v, h | .range _, v, h
    | .union_ _ _, v, h | .recAdt _ _, v, h | .recSelf _, v, h
    | .adtEnum _ _, v, h | .nonZero _ _, v, h | .float _, v, h
    | .dynTrait _, v, h | .dynMetadata _, v, h | .fmtFormatter, v, h
    | .simd _ _ _, v, h | .fnDef _, v, h | .fnPtr _, v, h
    | .unsafeCell _, v, h | .atomic _, v, h | .unsupported, v, h => by
      exact (h.leaf rfl).2

  /-- `ValOk.check` for each element. -/
  theorem ValsOk.check {m : MemoryState} {W : WriteSet} :
      ∀ {tys : List MirTy} {vs : List Val}, ValsOk m W tys vs →
        checkValV2List vs tys = true
    | [], [], _ => rfl
    | [], _ :: _, h => absurd h id
    | _ :: _, [], h => absurd h id
    | ty :: tys, v :: vs, h => by
      change (checkValV2 v ty && checkValV2List vs tys) = true
      rw [ValOk.check (ty := ty) (v := v) h.1,
        ValsOk.check (tys := tys) (vs := vs) h.2]
      rfl
end

mutual
  /-- Valid values stay valid while memory evolves. -/
  theorem ValOk.ext {W : WriteSet} {B m : MemoryState} (hExt : MemExt W B m)
      : ∀ {ty : MirTy} {v : Val}, ValOk B W ty v → ValOk m W ty v
    | .ref mu ty, v, h => by
      induction h.ref_inv with
      | inl h =>
        exact match h with
        | ⟨w, s, p, len, ht, hv, hS⟩ => by
          subst ht
          subst hv
          exact .ref ⟨w, s, rfl, hS.ext hExt⟩
      | inr h =>
        exact match h with
        | ⟨p, aid, hv, hw, hp, hP⟩ => by
          subst hv
          exact .ref ⟨hw, aid, hp, hP.ext hExt⟩
    | .struct_ l fs, v, h => by
      exact match h.struct_inv with
      | ⟨vs, hv, hs⟩ => by
        subst hv
        exact .struct_ (ValsOk.ext hExt (tys := fs) (vs := vs) hs)
    | .tuple fs, v, h => by
      exact match h.tuple_inv with
      | ⟨vs, hv, hs⟩ => by
        subst hv
        exact .tuple (ValsOk.ext hExt (tys := fs) (vs := vs) hs)
    | .option ty, v, h => by
      exact match h.option_inv with
      | .inl hv => by subst hv; exact .ofNone
      | .inr ⟨x, hv, hx⟩ => by
        subst hv
        exact .ofSome (ValOk.ext hExt (ty := ty) (v := x) hx)
    | .bool, v, h | .int _ _, v, h | .unit, v, h | .never, v, h
    | .char, v, h | .ordering, v, h | .enum _, v, h | .rawPtr _ _, v, h
    | .slice _, v, h | .str, v, h | .array _ _, v, h | .vec _, v, h
    | .box _, v, h | .rangeTo _, v, h | .rangeFrom _, v, h | .range _, v, h
    | .union_ _ _, v, h | .recAdt _ _, v, h | .recSelf _, v, h
    | .adtEnum _ _, v, h | .nonZero _ _, v, h | .float _, v, h
    | .dynTrait _, v, h | .dynMetadata _, v, h | .fmtFormatter, v, h
    | .simd _ _ _, v, h | .fnDef _, v, h | .fnPtr _, v, h
    | .unsafeCell _, v, h | .atomic _, v, h | .unsupported, v, h => by
      exact .plain (h.leaf rfl).1 (h.leaf rfl).2

  /-- `ValOk.ext` for each element. -/
  theorem ValsOk.ext {W : WriteSet} {B m : MemoryState} (hExt : MemExt W B m)
      : ∀ {tys : List MirTy} {vs : List Val},
        ValsOk B W tys vs → ValsOk m W tys vs
    | [], [], _ => True.intro
    | [], _ :: _, h => absurd h id
    | _ :: _, [], h => absurd h id
    | ty :: tys, v :: vs, h =>
      ⟨ValOk.ext hExt (ty := ty) (v := v) h.1,
        ValsOk.ext hExt (tys := tys) (vs := vs) h.2⟩
end

/-! ## The reference check of the semantics -/

/-- Types for which `ValOk.refsValid` applies, up to nesting depth `n`. Enums
are left out: the semantics walks their payload, and the checker never retags
one. -/
@[expose] noncomputable def retagAt : Nat → MirTy → Bool
  | 0, _ => false
  | n + 1, ty =>
    match ty with
    | .adtEnum _ _ => false
    | .struct_ _ fs => fs.all (retagAt n)
    | .tuple fs => fs.all (retagAt n)
    | .option ty => retagAt n ty
    | _ => true

/-- `retagAt` for the depth that the checker supports. -/
@[expose] noncomputable def isRetagTy (ty : MirTy) : Bool := retagAt tyDepth ty

/-- `isRetagTy` for each element. -/
@[expose] noncomputable def isRetagTys (tys : List MirTy) : Bool :=
  tys.all isRetagTy

theorem refsValidArray_int (m : MemoryState) (w : IntWidth) (s : Bool) :
    ∀ vs : List Val, refsValidInMemArray m (.int w s) vs = true
  | [] => rfl
  | v :: vs => by
    unfold refsValidInMemArray
    rw [refsValidArray_int m w s vs]
    cases v <;> rfl

theorem array_val_inv {v : Val} {e : MirTy} {n : Nat}
    (h : checkValV2 v (.array e n) = true) : ∃ vs, v = .array vs := by
  cases v with
  | array vs => exact ⟨vs, rfl⟩
  | boxPtr p l => cases l <;> injection h
  | optionVal o => cases o <;> injection h
  | _ => injection h

theorem refsValid_ref (m : MemoryState) (mu : Mutability) (ty : MirTy)
    (v : Val) : refsValidInMem m (.ref mu ty) v =
      match refValidInMem m mu ty v with
      | .ok () => true
      | .error _ => false := by
  cases v <;> rfl

theorem ref_refsValid {m : MemoryState} {mu : Mutability} {ty : MirTy}
    {v : Val} (h : refValidInMem m mu ty v = .ok ()) :
    refsValidInMem m (.ref mu ty) v = true := by
  rw [refsValid_ref, h]

/-- `ValOk` implies the reference check that the semantics repeats. -/
theorem ValOk.refsValidAt {m : MemoryState} {W : WriteSet} : ∀ {n : Nat}
    {ty : MirTy} {v : Val}, ValOk m W ty v → retagAt n ty = true →
      refsValidInMem m ty v = true := by
  intro n
  induction n with
  | zero => intro ty v _ hr; injection hr
  | succ n ih =>
    have hList : ∀ {tys : List MirTy} {vs : List Val}, ValsOk m W tys vs →
        tys.all (retagAt n) = true → refsValidInMemList m tys vs = true := by
      intro tys
      induction tys with
      | nil =>
        intro vs h _
        cases vs with
        | nil => rfl
        | cons v vs => exact absurd h id
      | cons ty tys ihs =>
        intro vs h hr
        cases vs with
        | nil => exact absurd h id
        | cons v vs =>
          have hr' : (retagAt n ty && tys.all (retagAt n)) = true := hr
          change (refsValidInMem m ty v && refsValidInMemList m tys vs) = true
          rw [ih h.1 (bool_and_left hr'), ihs h.2 (bool_and_right hr')]
          rfl
    intro ty v h hr
    cases ty with
    | ref mu ty => exact ref_refsValid h.ref_refValid
    | struct_ l fs =>
      exact match h.struct_inv with
      | ⟨vs, hv, hs⟩ => by subst hv; exact hList hs hr
    | tuple fs =>
      exact match h.tuple_inv with
      | ⟨vs, hv, hs⟩ => by subst hv; exact hList hs hr
    | option ty =>
      exact match h.option_inv with
      | .inl hv => by subst hv; rfl
      | .inr ⟨x, hv, hx⟩ => by subst hv; exact ih (ty := ty) hx hr
    | array e k =>
      have hl := h.leaf rfl
      cases e with
      | int w s =>
        exact match array_val_inv hl.2 with
        | ⟨vs, hv⟩ => by
          subst hv
          exact refsValidArray_int m w s vs
      | _ => injection hl.1
    | adtEnum _ _ => injection hr
    | bool => cases v <;> rfl
    | int _ _ => cases v <;> rfl
    | unit => cases v <;> rfl
    | char => cases v <;> rfl
    | ordering => cases v <;> rfl
    | range _ => cases v <;> rfl
    | rangeTo _ => cases v <;> rfl
    | rangeFrom _ => cases v <;> rfl
    | _ => injection (h.leaf rfl).1

theorem ValOk.refsValid {m : MemoryState} {W : WriteSet} {ty : MirTy} {v : Val}
    (h : ValOk m W ty v) (hr : isRetagTy ty = true) :
    refsValidInMem m ty v = true :=
  h.refsValidAt hr

/-- `ValOk.refsValid` for each element. -/
theorem ValsOk.refsValid {m : MemoryState} {W : WriteSet} :
    ∀ {tys : List MirTy} {vs : List Val}, ValsOk m W tys vs →
      isRetagTys tys = true → refsValidInMemList m tys vs = true
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => absurd h id
  | _ :: _, [], h, _ => absurd h id
  | ty :: tys, v :: vs, h, hr => by
    have hr' : (isRetagTy ty && isRetagTys tys) = true := hr
    change (refsValidInMem m ty v && refsValidInMemList m tys vs) = true
    rw [ValOk.refsValid h.1 (bool_and_left hr'),
      ValsOk.refsValid (tys := tys) (vs := vs) h.2 (bool_and_right hr')]
    rfl

/-! ## Reading components -/

/-- Component `i` of a tuple or struct value. -/
theorem ValsOk.get {m : MemoryState} {W : WriteSet} :
    ∀ {tys : List MirTy} {vs : List Val} {i : Nat} {ty : MirTy},
      ValsOk m W tys vs → Trusted.MirSemantics.getElem? tys i = some ty →
      ∃ v, Trusted.MirSemantics.getElem? vs i = some v ∧ ValOk m W ty v
  | [], _, _, _, _, h => by injection h
  | _ :: _, [], _, _, h, _ => absurd h id
  | ty :: _, v :: _, 0, _, h, hi => by
    injection hi with hi
    subst hi
    exact ⟨v, rfl, h.1⟩
  | _ :: tys, _ :: vs, i + 1, _, h, hi =>
    ValsOk.get (tys := tys) (vs := vs) (i := i) h.2 hi

end Anneal.AutoV2
