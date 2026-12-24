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
public import Init.Data.List.Basic
public import Init.Control.Except
public import Trusted
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.MirWp.Core
public import Anneal.MirWp.Scalars
public import Anneal.MirWp.V2Memory.Core

public section

/-!
# References to places that hold references. (`Anneal.MirWp.V2Memory.RefHolder`)

`refValidInMem` checks a reference to a place that itself holds references
(`isRefHolderTyV2`), such as `&StructWithRef`, `&mut Option<&T>`, or `&mut &T`,
with `refHolderValidV2`. These lemmas say what a proof may assume about such a
reference without unfolding the check: where it points, and that it stays valid
when memory it does not mention changes hands or `&mut` is weakened to `&`.

The claim about a crate also covers what a function leaves in the memory of its
caller, if it can store a reference there (`LeavesCallersSafeV2`). The last
section shows that nothing changes for a crate without such a function. For
others, it proves the new part from a postcondition, for a call that leaves the
memory as it was, and for one that stores a pointer to a live allocation.
-/

namespace Anneal.MirWp

open Trusted.MirAst Trusted.MirSemantics
open V2Memory.Internal

private theorem or_eq_false_left {a b : Bool} (h : (a || b) = false) :
    a = false := by
  cases a with
  | false => rfl
  | true => cases h

private theorem eq_true_of_not_eq_false {b : Bool} (h : (!b) = false) :
    b = true := by
  cases b with
  | true => rfl
  | false => cases h

/-- A type of sized data without references holds no pointer. -/
theorem tyHasPtrOrRefLeafV2_of_sizedNoRef :
    ∀ {ty : MirTy}, isSizedNoRefV2Ty ty = true →
      tyHasPtrOrRefLeafV2 ty = false := by
  intro ty h
  cases ty with
  | bool | int _ _ | nonZero _ _ | float _ | simd _ _ _ | fnDef _ | fnPtr _
  | char | ordering | unit | never | enum _ => rfl
  | option _ =>
    unfold isSizedNoRefV2Ty at h
    exact (tyHasPtrOrRefLeafV2_of_sizedNoRef (bool_and_left h) :)
  | _ => cases h

/-- A type of sized data without references holds no reference in an element
either. -/
theorem tyHasRefLeafV2_of_sizedNoRef :
    ∀ {ty : MirTy}, isSizedNoRefV2Ty ty = true → tyHasRefLeafV2 ty = false := by
  intro ty h
  cases ty with
  | bool | int _ _ | nonZero _ _ | float _ | simd _ _ _ | fnDef _ | fnPtr _
  | char | ordering | unit | never | enum _ => rfl
  | option _ =>
    unfold isSizedNoRefV2Ty at h
    exact (tyHasRefLeafV2_of_sizedNoRef (bool_and_left h) :)
  | _ => cases h

mutual
  /-- Plain data holds no pointer. -/
  private theorem tyHasPtrOrRefLeafV2_of_data :
      ∀ (ty : MirTy), isSupportedV2DataTy ty = true →
        tyHasPtrOrRefLeafV2 ty = false
    | .array elem _, h => tyHasPtrOrRefLeafV2_of_data elem h
    | .struct_ _ fs, h => tyListHasPtrOrRefLeafV2_of_data fs h
    | .union_ _ fs, h => by
      change (!fs.isEmpty && isSupportedV2DataTyList fs && !tyListHasFnPtrV2 fs) = true at h
      exact tyListHasPtrOrRefLeafV2_of_data fs (bool_and_right (bool_and_left h))
    | .adtEnum _ vs, h => tyListHasPtrOrRefLeafV2_of_data vs h
    | .unsafeCell inner, h => tyHasPtrOrRefLeafV2_of_data inner h
    | .atomic inner, h => by
      cases inner <;> first | rfl | cases h
    | .tuple fs, h => by
      change (!isOverflowPairTy (.tuple fs) && isOverflowPairTy (.tuple fs)) = true at h
      cases hOv : isOverflowPairTy (.tuple fs) with
      | true => rw [hOv] at h; cases h
      | false => rw [hOv] at h; cases h
    | .bool, _ | .int _ _, _ | .nonZero _ _, _ | .float _, _ | .simd _ _ _, _
    | .fnDef _, _ | .fnPtr _, _ | .char, _ | .ordering, _ | .unit, _ | .never, _
    | .enum _, _ | .vec _, _ | .box _, _ | .slice _, _ | .unsupported, _
    | .str, _ | .recSelf _, _ | .fmtFormatter, _ => rfl
    | .ref _ _, h | .rawPtr _ _, h | .rangeTo _, h | .rangeFrom _, h
    | .range _, h | .option _, h | .recAdt _ _, h | .dynTrait _, h
    | .dynMetadata _, h => by
      change false = true at h
      cases h

  private theorem tyListHasPtrOrRefLeafV2_of_data :
      ∀ (ts : List MirTy), isSupportedV2DataTyList ts = true →
        tyListHasPtrOrRefLeafV2 ts = false
    | [], _ => rfl
    | t :: ts, h => by
      unfold isSupportedV2DataTyList at h
      unfold tyListHasPtrOrRefLeafV2
      rw [tyHasPtrOrRefLeafV2_of_data t (bool_and_left h),
        tyListHasPtrOrRefLeafV2_of_data ts (bool_and_right h)]
      rfl
end

mutual
  /-- Owned data holds no pointer but the handles of its buffers. -/
  private theorem tyHasPtrOrRefLeafV2_of_owned :
      ∀ (ty : MirTy), isOwnedDataTyV2 ty = true →
        tyHasPtrOrRefLeafV2 ty = false
    | .array elem _, h => tyHasPtrOrRefLeafV2_of_owned elem h
    | .struct_ _ fs, h => tyListHasPtrOrRefLeafV2_of_owned fs h
    | .adtEnum _ vs, h => tyListHasPtrOrRefLeafV2_of_owned vs h
    | .recAdt _ defn, h => tyHasPtrOrRefLeafV2_of_owned defn h
    | .unsafeCell inner, h => tyHasPtrOrRefLeafV2_of_owned inner h
    | .option inner, h => by
      cases inner with
      | vec _ | box _ => rfl
      | _ => exact tyHasPtrOrRefLeafV2_of_sizedNoRef (ty := .option _) h
    | .vec _, _ | .box _, _ => rfl
    | .union_ l fs, h => tyHasPtrOrRefLeafV2_of_data (.union_ l fs) h
    | .atomic inner, h => tyHasPtrOrRefLeafV2_of_data (.atomic inner) h
    | .tuple fs, h => tyHasPtrOrRefLeafV2_of_data (.tuple fs) h
    | .bool, _ | .int _ _, _ | .nonZero _ _, _ | .float _, _ | .simd _ _ _, _
    | .fnDef _, _ | .fnPtr _, _ | .char, _ | .ordering, _ | .unit, _ | .never, _
    | .enum _, _ | .slice _, _ | .unsupported, _ | .str, _ | .recSelf _, _
    | .fmtFormatter, _ => rfl
    | .ref m pt, h => tyHasPtrOrRefLeafV2_of_data (.ref m pt) h
    | .rawPtr m pt, h => tyHasPtrOrRefLeafV2_of_data (.rawPtr m pt) h
    | .rangeTo t, h => tyHasPtrOrRefLeafV2_of_data (.rangeTo t) h
    | .rangeFrom t, h => tyHasPtrOrRefLeafV2_of_data (.rangeFrom t) h
    | .range t, h => tyHasPtrOrRefLeafV2_of_data (.range t) h
    | .dynTrait i, h => tyHasPtrOrRefLeafV2_of_data (.dynTrait i) h
    | .dynMetadata i, h => tyHasPtrOrRefLeafV2_of_data (.dynMetadata i) h

  private theorem tyListHasPtrOrRefLeafV2_of_owned :
      ∀ (ts : List MirTy), isOwnedDataTyListV2 ts = true →
        tyListHasPtrOrRefLeafV2 ts = false
    | [], _ => rfl
    | t :: ts, h => by
      unfold isOwnedDataTyListV2 at h
      unfold tyListHasPtrOrRefLeafV2
      rw [tyHasPtrOrRefLeafV2_of_owned t (bool_and_left h),
        tyListHasPtrOrRefLeafV2_of_owned ts (bool_and_right h)]
      rfl
end

/-- Sized data without references is owned data. -/
private theorem isOwnedDataTyV2_of_sizedNoRef {ty : MirTy}
    (h : isSizedNoRefV2Ty ty = true) : isOwnedDataTyV2 ty = true := by
  cases ty with
  | bool | int _ _ | nonZero _ _ | float _ | fnDef _ | fnPtr _ | char | ordering
  | unit | never => rfl
  | simd _ _ _ | enum _ => exact h
  | option inner =>
    change (isHeapHandleTyV2 inner && isOwnedDataTyV2 inner ||
      isSizedNoRefV2Ty (.option inner)) = true
    rw [h, Bool.or_true]
  | _ => cases h

mutual
  /-- Plain data is owned data. -/
  private theorem isOwnedDataTyV2_of_data :
      ∀ (ty : MirTy), isSupportedV2DataTy ty = true → isOwnedDataTyV2 ty = true
    | .array elem _, h => isOwnedDataTyV2_of_data elem h
    | .struct_ _ fs, h => isOwnedDataTyListV2_of_data fs h
    | .adtEnum _ vs, h => isOwnedDataTyListV2_of_data vs h
    | .unsafeCell inner, h => isOwnedDataTyV2_of_data inner h
    | .option _, h | .vec _, h | .box _, h | .recAdt _ _, h => by
      change false = true at h
      cases h
    | .bool, h | .int _ _, h | .nonZero _ _, h | .float _, h | .simd _ _ _, h
    | .fnDef _, h | .fnPtr _, h | .char, h | .ordering, h | .unit, h | .never, h
    | .enum _, h | .slice _, h | .unsupported, h | .str, h | .recSelf _, h
    | .fmtFormatter, h | .ref _ _, h | .rawPtr _ _, h | .rangeTo _, h
    | .rangeFrom _, h | .range _, h | .dynTrait _, h | .dynMetadata _, h
    | .union_ _ _, h | .atomic _, h | .tuple _, h => h

  private theorem isOwnedDataTyListV2_of_data :
      ∀ (ts : List MirTy), isSupportedV2DataTyList ts = true →
        isOwnedDataTyListV2 ts = true
    | [], _ => rfl
    | t :: ts, h => by
      unfold isSupportedV2DataTyList at h
      unfold isOwnedDataTyListV2
      rw [isOwnedDataTyV2_of_data t (bool_and_left h),
        isOwnedDataTyListV2_of_data ts (bool_and_right h)]
      rfl
end

mutual
  /-- Owned data holds no range, so `isRangeDataTyV2` admits only plain data of
  it. -/
  private theorem isSupportedV2DataTy_of_owned_range :
      ∀ (ty : MirTy), isOwnedDataTyV2 ty = true → isRangeDataTyV2 ty = true →
        isSupportedV2DataTy ty = true
    | .struct_ _ fs, h, r => isSupportedV2DataTyList_of_owned_range fs h r
    | .adtEnum _ vs, h, r => isSupportedV2DataTyList_of_owned_range vs h r
    | .range _, h, _ => h
    | .bool, _, r | .int _ _, _, r | .nonZero _ _, _, r | .float _, _, r
    | .simd _ _ _, _, r | .fnDef _, _, r | .fnPtr _, _, r | .char, _, r
    | .ordering, _, r | .unit, _, r | .never, _, r | .enum _, _, r
    | .slice _, _, r | .unsupported, _, r | .str, _, r | .recSelf _, _, r
    | .fmtFormatter, _, r | .ref _ _, _, r | .rawPtr _ _, _, r
    | .rangeTo _, _, r | .rangeFrom _, _, r | .dynTrait _, _, r
    | .dynMetadata _, _, r | .union_ _ _, _, r | .atomic _, _, r
    | .tuple _, _, r | .array _ _, _, r | .unsafeCell _, _, r | .option _, _, r
    | .vec _, _, r | .box _, _, r | .recAdt _ _, _, r => r

  private theorem isSupportedV2DataTyList_of_owned_range :
      ∀ (ts : List MirTy), isOwnedDataTyListV2 ts = true →
        isRangeDataTyListV2 ts = true → isSupportedV2DataTyList ts = true
    | [], _, _ => rfl
    | t :: ts, h, r => by
      unfold isOwnedDataTyListV2 at h
      unfold isRangeDataTyListV2 at r
      unfold isSupportedV2DataTyList
      rw [isSupportedV2DataTy_of_owned_range t (bool_and_left h) (bool_and_left r),
        isSupportedV2DataTyList_of_owned_range ts (bool_and_right h) (bool_and_right r)]
      rfl
end

/-- A place of owned data is followed neither for references nor for an
iterator. -/
private theorem isRefPlaceTyV2_of_owned {pt : MirTy}
    (h : isOwnedDataTyV2 pt = true) :
    (isRefPlaceTyV2 pt || isIteratorTyV2 pt) = false := by
  have leaf := tyHasPtrOrRefLeafV2_of_owned pt h
  have state : isSliceIteratorState pt = false := by
    cases pt with
    | struct_ l fs =>
      cases fs with
      | nil => rfl
      | cons t ts =>
        cases t with
        | ref _ _ => cases leaf
        | _ => rfl
    | _ => rfl
  have holder : isRefHolderTyV2 pt = false := by
    cases pt with
    | ref _ _ => cases leaf
    | option inner =>
      cases inner with
      | ref _ _ => cases leaf
      | _ => rfl
    | struct_ l fs =>
      change tyListHasPtrOrRefLeafV2 fs = false at leaf
      unfold isRefHolderTyV2
      dsimp only
      rw [leaf]
      rfl
    | adtEnum l vs =>
      unfold isRefHolderTyV2
      dsimp only
      rw [h]
      rfl
    | _ => rfl
  have range : (isRangeDataTyV2 pt && !isSupportedV2DataTy pt) = false := by
    cases r : isRangeDataTyV2 pt with
    | false => rfl
    | true => rw [isSupportedV2DataTy_of_owned_range pt h r]; rfl
  unfold isRefPlaceTyV2 isIteratorTyV2
  rw [holder, state, range]
  rfl

/-- A place that an admitted 1-level reference may point to is followed neither
for references nor for an iterator, so the two ways to check a reference do not
overlap. -/
theorem isRefPlaceTyV2_of_inner {pt : MirTy}
    (h : isNestedRefInnerPointeeV2 pt = true) :
    (isRefPlaceTyV2 pt || isIteratorTyV2 pt) = false := by
  have flat : (isSupportedV2PointeeTy pt || isOwnedDataTyV2 pt) = true →
      (isRefPlaceTyV2 pt || isIteratorTyV2 pt) = false := by
    intro h
    cases hOwned : isOwnedDataTyV2 pt with
    | true => exact isRefPlaceTyV2_of_owned hOwned
    | false =>
      rw [hOwned, Bool.or_false] at h
      cases pt with
      | atomic inner =>
        change (isSupportedV2DataTy (.atomic inner) &&
          !isSupportedV2DataTy (.atomic inner)) = false
        cases isSupportedV2DataTy (.atomic inner) <;> rfl
      | _ =>
        cases hSized : isSizedNoRefV2Ty _ with
        | true => rw [isOwnedDataTyV2_of_sizedNoRef hSized] at hOwned; cases hOwned
        | false =>
          unfold isSupportedV2PointeeTy at h
          dsimp only at h
          rw [hSized, Bool.false_or] at h
          rw [isOwnedDataTyV2_of_data _ h] at hOwned
          cases hOwned
  cases pt with
  | slice _ | ref _ _ | rawPtr _ _ => cases h
  | vec _ | box _ => rfl
  | _ => exact flat h

mutual
  /-- Reference data that holds any pointer holds a reference, by its shape. -/
  private theorem tyHasRefLeafV2_of_refData :
      ∀ (ty : MirTy), isRefDataTyV2 ty = true → tyHasPtrOrRefLeafV2 ty = true →
        tyHasRefLeafV2 ty = true
    | .ref _ _, _, _ => rfl
    | .struct_ _ fs, h, p => tyListHasRefLeafV2_of_refData fs h p
    | .adtEnum _ vs, h, p => tyListHasRefLeafV2_of_refData vs h p
    | .option inner, h, p => by
      cases inner with
      | ref _ _ => rfl
      | _ =>
        have none_ := tyHasPtrOrRefLeafV2_of_owned (.option _) (bool_and_left h)
        rw [none_] at p
        cases p
    | .range t, h, p => by
      cases t with
      | int w s => cases p
      | _ =>
        have none_ := tyHasPtrOrRefLeafV2_of_owned (.range _) (bool_and_left h)
        rw [none_] at p
        cases p
    | .array t n, h, p => by
      rw [tyHasPtrOrRefLeafV2_of_owned (.array t n) (bool_and_left h)] at p; cases p
    | .tuple fs, h, p => by
      rw [tyHasPtrOrRefLeafV2_of_owned (.tuple fs) (bool_and_left h)] at p; cases p
    | .union_ l fs, h, p => by
      rw [tyHasPtrOrRefLeafV2_of_owned (.union_ l fs) (bool_and_left h)] at p; cases p
    | .recAdt i t, h, p => by
      rw [tyHasPtrOrRefLeafV2_of_owned (.recAdt i t) (bool_and_left h)] at p; cases p
    | .unsafeCell t, h, p => by
      rw [tyHasPtrOrRefLeafV2_of_owned (.unsafeCell t) (bool_and_left h)] at p; cases p
    | .atomic t, h, p => by
      rw [tyHasPtrOrRefLeafV2_of_owned (.atomic t) (bool_and_left h)] at p; cases p
    | .rangeTo t, h, p => by
      rw [tyHasPtrOrRefLeafV2_of_owned (.rangeTo t) (bool_and_left h)] at p; cases p
    | .rangeFrom t, h, p => by
      rw [tyHasPtrOrRefLeafV2_of_owned (.rangeFrom t) (bool_and_left h)] at p; cases p
    | .rawPtr m t, h, p => by
      rw [tyHasPtrOrRefLeafV2_of_owned (.rawPtr m t) (bool_and_left h)] at p; cases p
    | .dynTrait i, h, p => by
      rw [tyHasPtrOrRefLeafV2_of_owned (.dynTrait i) (bool_and_left h)] at p; cases p
    | .dynMetadata i, h, p => by
      rw [tyHasPtrOrRefLeafV2_of_owned (.dynMetadata i) (bool_and_left h)] at p; cases p
    | .bool, _, p | .int _ _, _, p | .nonZero _ _, _, p | .float _, _, p
    | .simd _ _ _, _, p | .fnDef _, _, p | .fnPtr _, _, p | .char, _, p
    | .ordering, _, p | .unit, _, p | .never, _, p | .enum _, _, p
    | .vec _, _, p | .box _, _, p | .slice _, _, p | .unsupported, _, p
    | .str, _, p | .recSelf _, _, p | .fmtFormatter, _, p => by cases p

  private theorem tyListHasRefLeafV2_of_refData :
      ∀ (ts : List MirTy), isRefDataTyListV2 ts = true →
        tyListHasPtrOrRefLeafV2 ts = true → tyListHasRefLeafV2 ts = true
    | [], _, p => by cases p
    | t :: ts, h, p => by
      unfold isRefDataTyListV2 at h
      unfold tyListHasPtrOrRefLeafV2 at p
      unfold tyListHasRefLeafV2
      cases hp : tyHasPtrOrRefLeafV2 t with
      | true =>
        rw [tyHasRefLeafV2_of_refData t (bool_and_left h) hp]
        rfl
      | false =>
        rw [hp, Bool.false_or] at p
        rw [tyListHasRefLeafV2_of_refData ts (bool_and_right h) p, Bool.or_true]
end

/-- `tyHasRefLeafV2` covers every place that the model follows and that holds a
pointer. So the predicates that rest on it, such as `tyStoresRefsV2`, miss none
of them. -/
theorem tyHasRefLeafV2_of_holder {ty : MirTy} (h : isRefHolderTyV2 ty = true)
    (p : tyHasPtrOrRefLeafV2 ty = true) : tyHasRefLeafV2 ty = true := by
  cases ty with
  | ref _ _ => rfl
  | option inner =>
    cases inner with
    | ref _ _ => rfl
    | _ => cases h
  | struct_ l fs => exact tyListHasRefLeafV2_of_refData fs (bool_and_right h) p
  | adtEnum l vs => exact tyListHasRefLeafV2_of_refData vs (bool_and_right h) p
  | _ => cases h

/-- Split a check that takes one of two branches. -/
theorem ite_eq_ok_cases {α : Type} {c : Bool} {x y : Except FaultKind α}
    {v : α} (h : (if c = true then x else y) = .ok v) :
    (c = true ∧ x = .ok v) ∨ (c = false ∧ y = .ok v) := by
  cases c with
  | true => exact Or.inl ⟨rfl, h⟩
  | false => exact Or.inr ⟨rfl, h⟩

/-- Split a step that takes one of two branches. -/
private theorem ite_eq_step_cases {c : Bool} {x y : StepResult State TerminalOut}
    {s : State} (h : (if c = true then x else y) = .step s) :
    x = .step s ∨ y = .step s := by
  cases c with
  | true => exact Or.inl h
  | false => exact Or.inr h

/-- A place of references that `loadRefHolderV2` accepts lies in a live
allocation, in bounds and aligned, and holds the value read. -/
theorem loadRefHolderV2_inv {m : MemoryState} {isMut : Bool} {ty : MirTy}
    {p : PtrVal} {aid : AllocId} {v : Val}
    (h : loadRefHolderV2 m isMut ty p = .ok (aid, v)) :
    ∃ lay a, layoutOfTyV2 ty = some lay ∧ p.allocId = some aid ∧
      findAllocation aid m.allocations = some a ∧
      (!a.live || !isInBounds a p.offsetBytes.toNat lay.size ||
        !isAligned a p.offsetBytes.toNat lay.alignLog2 ||
        (isMut && !Mutability.beq a.mutability .mut)) = false ∧
      decodeValV2 profileV2TargetEndian ty
        ((a.bytes.drop p.offsetBytes.toNat).take lay.size) = .ok (some v) := by
  unfold loadRefHolderV2 at h
  cases hL : layoutOfTyV2 ty with
  | none => rw [hL] at h; cases h
  | some lay =>
    rw [hL] at h
    cases hA : p.allocId with
    | none => rw [hA] at h; cases h
    | some aid' =>
      rw [hA] at h
      dsimp only at h
      cases hF : findAllocation aid' m.allocations with
      | none => rw [hF] at h; cases h
      | some a =>
        rw [hF] at h
        dsimp only at h
        let ⟨hB, h1⟩ := ite_err_eq_ok h
        cases hD : decodeValV2 profileV2TargetEndian ty
            ((a.bytes.drop p.offsetBytes.toNat).take lay.size) with
        | error k => rw [hD] at h1; cases h1
        | ok o =>
          rw [hD] at h1
          cases o with
          | none => cases h1
          | some v' =>
            cases h1
            exact ⟨lay, a, rfl, rfl, hF, hB, hD⟩

/-- `loadRefHolderV2` accepts a place that meets the conditions of
`loadRefHolderV2_inv`. -/
theorem loadRefHolderV2_ok {m : MemoryState} {isMut : Bool} {ty : MirTy}
    {p : PtrVal} {aid : AllocId} {v : Val} {lay : LayoutData} {a : Allocation}
    (hL : layoutOfTyV2 ty = some lay) (hA : p.allocId = some aid)
    (hF : findAllocation aid m.allocations = some a)
    (hB : (!a.live || !isInBounds a p.offsetBytes.toNat lay.size ||
      !isAligned a p.offsetBytes.toNat lay.alignLog2 ||
      (isMut && !Mutability.beq a.mutability .mut)) = false)
    (hD : decodeValV2 profileV2TargetEndian ty
      ((a.bytes.drop p.offsetBytes.toNat).take lay.size) = .ok (some v)) :
    loadRefHolderV2 m isMut ty p = .ok (aid, v) := by
  unfold loadRefHolderV2
  rw [hL, hA]
  dsimp only
  rw [hF]
  dsimp only
  rw [ite_bool_false hB, hD]

/-- A place that may be written may also be read. -/
theorem loadRefHolderV2_shared_of_mut {m : MemoryState} {ty : MirTy}
    {p : PtrVal} {r : AllocId × Val}
    (h : loadRefHolderV2 m true ty p = .ok r) :
    loadRefHolderV2 m false ty p = .ok r := by
  let ⟨_, _⟩ := r
  let ⟨_, _, hL, hA, hF, hB, hD⟩ := loadRefHolderV2_inv h
  exact loadRefHolderV2_ok hL hA hF
    (by rw [or_eq_false_left hB]; rfl) hD

/-- `loadRefHolderV2` reads memory only through its allocations. -/
theorem loadRefHolderV2_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (isMut : Bool) (ty : MirTy)
    (p : PtrVal) :
    loadRefHolderV2 m1 isMut ty p = loadRefHolderV2 m2 isMut ty p := by
  unfold loadRefHolderV2
  rw [hEq]

/-- `refDataValidV2` at a thin reference: a place that holds references or an
iterator is followed, and any other pointee is checked where it stands. -/
theorem refDataValidV2_ref_ptr (m : MemoryState) (vis : List AllocId)
    (reqMut : Mutability) (pt : MirTy) (p : PtrVal) :
    refDataValidV2 m vis (.ref reqMut pt) (.ptr p) =
      if isRefPlaceTyV2 pt || isIteratorTyV2 pt then
        match loadRefHolderV2 m (Mutability.beq reqMut .mut) pt p with
        | .error k => .error k
        | .ok (aid, v) => refDataValidV2 m (aid :: vis) pt v
      else
        ptrValidInMemFromV2 m (Mutability.beq reqMut .mut) vis pt p := by
  cases pt <;> rfl

/-- A valid reference to a place that holds references or an iterator: the type
of the place, where it lies, what it holds, and the validity of the references
there. -/
theorem refHolderValidV2_inv {m : MemoryState} {reqMut : Mutability}
    {pt : MirTy} {p : PtrVal} (h : refHolderValidV2 m reqMut pt p = .ok ()) :
    (isRefHolderTyV2 pt || isIteratorTyV2 pt) = true ∧ ∃ aid v,
      loadRefHolderV2 m (Mutability.beq reqMut .mut) pt p = .ok (aid, v) ∧
      refDataValidV2 m [aid] pt v = .ok () := by
  unfold refHolderValidV2 at h
  let ⟨hH, h1⟩ := ite_err_eq_ok h
  refine ⟨eq_true_of_not_eq_false hH, ?_⟩
  cases hL : loadRefHolderV2 m (Mutability.beq reqMut .mut) pt p with
  | error k => rw [hL] at h1; cases h1
  | ok r =>
    let ⟨aid, v⟩ := r
    rw [hL] at h1
    exact ⟨aid, v, rfl, h1⟩

/-- Weaken a valid `&mut` to a place that holds references to a shared
reference. -/
theorem refHolderValidV2_shared_of_mut {m : MemoryState} {pt : MirTy}
    {p : PtrVal} (h : refHolderValidV2 m .mut pt p = .ok ()) :
    refHolderValidV2 m .shared pt p = .ok () := by
  let ⟨hH, _, _, hL, hV⟩ := refHolderValidV2_inv h
  unfold refHolderValidV2
  rw [hH, show loadRefHolderV2 m (Mutability.beq .shared .mut) pt p = _ from
    loadRefHolderV2_shared_of_mut hL]
  exact hV

/-- A valid reference to a place that holds references points into a live
allocation of `m`. -/
theorem refHolderValidV2_live {m : MemoryState} {reqMut : Mutability}
    {pt : MirTy} {p : PtrVal} (h : refHolderValidV2 m reqMut pt p = .ok ()) :
    ∃ aid a, p.allocId = some aid ∧
      findAllocation aid m.allocations = some a ∧ a.live = true := by
  let ⟨_, _, _, hL, _⟩ := refHolderValidV2_inv h
  let ⟨_, _, _, hA, hF, hB, _⟩ := loadRefHolderV2_inv hL
  exact ⟨_, _, hA, hF, eq_true_of_not_eq_false
    (or_eq_false_left (or_eq_false_left (or_eq_false_left hB)))⟩

/-- A valid reference to a place that holds references points into an
allocation of `m`. -/
theorem refHolderValidV2_alloc {m : MemoryState} {reqMut : Mutability}
    {pt : MirTy} {p : PtrVal} (h : refHolderValidV2 m reqMut pt p = .ok ()) :
    ∃ aid a, p.allocId = some aid ∧
      findAllocation aid m.allocations = some a :=
  let ⟨aid, a, hA, hF, _⟩ := refHolderValidV2_live h
  ⟨aid, a, hA, hF⟩

/-! ## Leaving a call -/

/-- The claim about a program in which no body can store a reference in the
memory of its caller has no part about what its calls leave there. -/
theorem withCallersSafeV2_eq {p : Program} {exits claim : Prop}
    (hNoStore : p.bodies.any bodyStoresRefsV2 = false) :
    withCallersSafeV2 p exits claim = claim := by
  unfold withCallersSafeV2
  rw [hNoStore, Bool.and_false]

/-- For any program, the claim holds if both of its parts do. -/
theorem withCallersSafeV2_intro {p : Program} {exits claim : Prop}
    (hClaim : claim) (hExits : exits) : withCallersSafeV2 p exits claim := by
  unfold withCallersSafeV2
  cases Nat.beq p.mirProfileVersion 2 && p.bodies.any bodyStoresRefsV2 with
  | false => exact hClaim
  | true => exact ⟨hClaim, hExits⟩

/-- For such a program the claim is by definition the one without that part,
whatever the code and the specifications are, so a proof that does not mention
it is unchanged. This program has one function, with the parameters
`&mut usize`, `&[u8]`, and `&mut Vec<usize>`. -/
theorem canary_crateTheoremV2_rfl (code : List BasicBlock) (specs : SpecsV2) :
    let word := MirTy.int .isize false
    let p : Program := {
      scope := .crate
      pointerWidthBits := 64
      mirProfileVersion := 2
      bodies := [{
        argumentCount := 3
        locals := [.unit, .ref .mut word, .ref .shared (.slice (.int .i8 false)),
          .ref .mut (.vec word)]
        basicBlocks := code }] }
    CrateTheoremV2 ⟨p, specs⟩ =
      (p.scope = .crate ∧ everyX86Machine p (fun m =>
        @ProgramVerifiedV2 (targetByteOrder p.target) p.target.layoutProfile m
          specs)) :=
  rfl

/-- The calls to a body leave their callers safe if every outcome that the
postcondition of a call allows does. -/
theorem bodyLeavesCallerSafeV2_of_post {p : Program} {defId : DefId}
    {body : Body} {safetyPre : Query → Prop} {post : Query → TerminalOut → Prop}
    (h : ∀ q, ValidEntryArgsV2 body q → (body.isUnsafe = true → safetyPre q) →
      SatisfiesPostV2 (entryProgForBody p defId) q (post q))
    (hSafe : ∀ q out, post q out → leavesCallerSafeV2 q.callerMem out = true) :
    BodyLeavesCallerSafeV2 p defId body safetyPre :=
  fun q hArgs hSafety out hOut => hSafe q out ((h q hArgs hSafety).2 out hOut)

/-- Bytes that a call left as they were gain no pointer. -/
theorem bytesGainUnusablePtrV2_self (after : List Allocation) :
    ∀ bs : List AllocByte, bytesGainUnusablePtrV2 after bs bs = false
  | [] => rfl
  | .uninit :: rest => bytesGainUnusablePtrV2_self after rest
  | .init _ none :: rest => bytesGainUnusablePtrV2_self after rest
  | .init x (some aid) :: rest => by
    change ((!callerCanUseV2 after aid &&
        !(Nat.beq x.toNat x.toNat && Nat.beq aid aid)) ||
      bytesGainUnusablePtrV2 after rest rest) = false
    rw [Nat.beq_refl, Nat.beq_refl, bytesGainUnusablePtrV2_self after rest]
    exact (Bool.or_false _).trans (Bool.and_false _)

/-- Bytes whose pointers all lead to memory that the caller can use gain no
other pointer, whatever they replace. -/
theorem bytesGainUnusablePtrV2_of_usable {after : List Allocation} :
    ∀ (old bs : List AllocByte),
      (∀ x aid, AllocByte.init x (some aid) ∈ bs →
        callerCanUseV2 after aid = true) →
      bytesGainUnusablePtrV2 after old bs = false
  | _, [], _ => rfl
  | old, .uninit :: rest, h | old, .init _ none :: rest, h =>
    bytesGainUnusablePtrV2_of_usable old.tail rest
      (fun x aid hx => h x aid (.tail _ hx))
  | old, .init x (some aid) :: rest, h => by
    change ((!callerCanUseV2 after aid && !startsWithPtrByteV2 x aid old) ||
      bytesGainUnusablePtrV2 after old.tail rest) = false
    rw [h x aid (.head _), bytesGainUnusablePtrV2_of_usable old.tail rest
      (fun x aid hx => h x aid (.tail _ hx))]
    rfl

private theorem bytesGainUnusablePtrV2_store_start {after : List Allocation} :
    ∀ (new old : List AllocByte),
      (∀ x aid, AllocByte.init x (some aid) ∈ new →
        callerCanUseV2 after aid = true) →
      bytesGainUnusablePtrV2 after old (new ++ old.drop new.length) = false
  | [], old, _ => bytesGainUnusablePtrV2_self after old
  | b :: rest, old, h => by
    have tail : bytesGainUnusablePtrV2 after old.tail
        (rest ++ old.drop (rest.length + 1)) = false := by
      have h := fun x aid hx => h x aid (.tail _ hx)
      cases old with
      | nil =>
        have := bytesGainUnusablePtrV2_store_start rest [] h
        rw [List.drop_nil] at this
        rw [List.drop_nil]
        exact this
      | cons _ old => exact bytesGainUnusablePtrV2_store_start rest old h
    cases b with
    | uninit => exact tail
    | init x prov =>
      cases prov with
      | none => exact tail
      | some aid =>
        change ((!callerCanUseV2 after aid && _) ||
          bytesGainUnusablePtrV2 after old.tail _) = false
        rw [h x aid (.head _)]
        exact tail

/-- Bytes in which a store replaced some gain no pointer but those that it
wrote. -/
theorem bytesGainUnusablePtrV2_store {after : List Allocation}
    {new : List AllocByte}
    (h : ∀ x aid, AllocByte.init x (some aid) ∈ new →
      callerCanUseV2 after aid = true) :
    ∀ (off : Nat) (old : List AllocByte),
      bytesGainUnusablePtrV2 after old
        (old.take off ++ new ++ old.drop (off + new.length)) = false
  | 0, old => by
    rw [Nat.zero_add]
    exact bytesGainUnusablePtrV2_store_start new old h
  | _ + 1, [] => by
    have := bytesGainUnusablePtrV2_store_start new [] h
    rw [List.drop_nil] at this
    rw [List.drop_nil]
    exact this
  | off + 1, b :: rest => by
    have tail := bytesGainUnusablePtrV2_store h off rest
    rw [Nat.add_right_comm]
    cases b with
    | uninit => exact tail
    | init x prov =>
      cases prov with
      | none => exact tail
      | some aid =>
        change ((!callerCanUseV2 after aid &&
            !(Nat.beq x.toNat x.toNat && Nat.beq aid aid)) ||
          bytesGainUnusablePtrV2 after rest (rest.take off ++ new ++
            rest.drop (off + new.length))) = false
        rw [Nat.beq_refl, Nat.beq_refl, tail]
        exact (Bool.or_false _).trans (Bool.and_false _)

/-- The caller can use every pointer that a call wrote if that holds for each
allocation that is live after the call. -/
theorem leavesUsablePtrsV2_of_bytes {before after : CallerMemory}
    (h : ∀ a, a ∈ after.allocations → a.live = true →
      bytesGainUnusablePtrV2 after.allocations
        (match findAllocation a.allocId before.allocations with
          | some c => c.bytes
          | none => []) a.bytes = false) :
    leavesUsablePtrsV2 before after = true := by
  have all : ∀ l : List Allocation, (∀ a, a ∈ l → a ∈ after.allocations) →
      l.all (fun a =>
        !a.live || !bytesGainUnusablePtrV2 after.allocations
          (match findAllocation a.allocId before.allocations with
            | some c => c.bytes
            | none => []) a.bytes) = true := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a rest ih =>
      intro hl
      change ((!a.live || !bytesGainUnusablePtrV2 after.allocations
          (match findAllocation a.allocId before.allocations with
            | some c => c.bytes
            | none => []) a.bytes) && _) = true
      rw [ih (fun b hb => hl b (.tail _ hb)), Bool.and_true]
      cases hLive : a.live with
      | false => rfl
      | true => rw [h a (hl a (.head _)) hLive]; rfl
  exact all after.allocations (fun _ ha => ha)

/-- The caller can use every pointer that a call wrote if each allocation that
is live after the call either has its old bytes or holds only pointers that the
caller can use. -/
theorem leavesUsablePtrsV2_of_allocations {before after : CallerMemory}
    (h : ∀ a, a ∈ after.allocations → a.live = true →
      (∃ c, findAllocation a.allocId before.allocations = some c ∧
        c.bytes = a.bytes) ∨
      (∀ x aid, AllocByte.init x (some aid) ∈ a.bytes →
        callerCanUseV2 after.allocations aid = true)) :
    leavesUsablePtrsV2 before after = true :=
  leavesUsablePtrsV2_of_bytes fun a ha hLive => by
    cases h a ha hLive with
    | inl hOld =>
      let ⟨c, hFind, hBytes⟩ := hOld
      rw [hFind]
      dsimp only
      rw [hBytes]
      exact bytesGainUnusablePtrV2_self _ _
    | inr hUsable => exact bytesGainUnusablePtrV2_of_usable _ _ hUsable

/-- A call that leaves the caller's memory as it was leaves the caller safe. -/
theorem leavesUsablePtrsV2_refl {cm : CallerMemory}
    (hCM : validCallerMemory cm = true) : leavesUsablePtrsV2 cm cm = true :=
  leavesUsablePtrsV2_of_allocations (fun a ha _ => .inl ⟨a, by
    have hFind := findAllocation_in_allocIdsValid [] cm.allocations []
      (fun _ h => by cases h) (fun _ h => by cases h) hCM a ha
    rw [List.nil_append] at hFind
    exact hFind, rfl⟩)

private theorem findAllocation_id {id : AllocId} :
    ∀ {l : List Allocation} {a : Allocation},
      findAllocation id l = some a → a.allocId = id
  | [], _, h => by cases h
  | x :: rest, a, h => by
    unfold findAllocation at h
    cases hx : Nat.beq x.allocId id with
    | true => rw [hx] at h; cases h; exact Nat.eq_of_beq_eq_true hx
    | false => rw [hx] at h; exact findAllocation_id h

private theorem findAllocation_replace {id : AllocId} {a' : Allocation} :
    ∀ l : List Allocation,
      findAllocation id (replaceAllocation a' l) =
        (findAllocation id l).map
          (fun c => if Nat.beq id a'.allocId then a' else c)
  | [] => rfl
  | x :: rest => by
    unfold replaceAllocation
    cases hx : Nat.beq x.allocId a'.allocId with
    | true =>
      have ex := Nat.eq_of_beq_eq_true hx
      rw [ite_bool_true rfl]
      unfold findAllocation
      rw [ex]
      cases hi : Nat.beq a'.allocId id with
      | true =>
        rw [Nat.eq_of_beq_eq_true hi]
        dsimp only [Option.map]
        rw [ite_bool_true rfl, ite_bool_true rfl]
        dsimp only
        rw [Nat.beq_refl]
        rfl
      | false =>
        rw [ite_bool_false rfl, ite_bool_false rfl]
        have hs : Nat.beq id a'.allocId = false := by
          cases h : Nat.beq id a'.allocId with
          | false => rfl
          | true =>
            rw [Nat.eq_of_beq_eq_true h, Nat.beq_refl] at hi
            cases hi
        rw [hs]
        cases findAllocation id rest <;> rfl
    | false =>
      rw [ite_bool_false rfl]
      unfold findAllocation
      cases hi : Nat.beq x.allocId id with
      | true =>
        rw [ite_bool_true rfl, ite_bool_true rfl]
        rw [← Nat.eq_of_beq_eq_true hi]
        dsimp only [Option.map]
        rw [hx]
        rfl
      | false =>
        rw [ite_bool_false rfl, ite_bool_false rfl]
        exact findAllocation_replace rest

private theorem findAllocation_extract {m : MemoryState} {id : AllocId} :
    ∀ l : List Allocation,
      findAllocation id (extractCallerAllocations m l) =
        (findAllocation id l).map
          (fun c => (findAllocation id m.allocations).getD c)
  | [] => rfl
  | x :: rest => by
    have hx : ((findAllocation x.allocId m.allocations).getD x).allocId =
        x.allocId := by
      cases h : findAllocation x.allocId m.allocations with
      | none => rfl
      | some y => exact findAllocation_id h
    change (if Nat.beq ((findAllocation x.allocId m.allocations).getD x).allocId
        id then some _ else _) = Option.map _ (if Nat.beq x.allocId id then
          some x else findAllocation id rest)
    rw [hx]
    cases hi : Nat.beq x.allocId id with
    | true =>
      rw [ite_bool_true rfl, ite_bool_true rfl, Nat.eq_of_beq_eq_true hi]
      rfl
    | false =>
      rw [ite_bool_false rfl, ite_bool_false rfl]
      exact findAllocation_extract rest

private theorem mem_extract {m : MemoryState} {b : Allocation} :
    ∀ {l : List Allocation}, b ∈ extractCallerAllocations m l →
      ∃ c, c ∈ l ∧ b = (findAllocation c.allocId m.allocations).getD c
  | [], h => by cases h
  | x :: rest, h => by
    cases h with
    | head _ => exact ⟨x, .head _, rfl⟩
    | tail _ h =>
      let ⟨c, hc, hb⟩ := mem_extract h
      exact ⟨c, .tail _ hc, hb⟩

/-- A call that writes the bytes `new` at offset `off` of the caller's
allocation `a`, and nothing else that the caller sees, leaves the caller safe if
every pointer in them leads to a live allocation of the caller. -/
theorem leavesUsablePtrsV2_store {cm : CallerMemory} {m : MemoryState}
    {a : Allocation} {off : Nat} {new : List AllocByte}
    (hCM : validCallerMemory cm = true)
    (hFind : findAllocation a.allocId cm.allocations = some a)
    (hMem : m.allocations = replaceAllocation
      { a with bytes := a.bytes.take off ++ new ++
          a.bytes.drop (off + new.length) } cm.allocations)
    (hNew : ∀ x aid, AllocByte.init x (some aid) ∈ new →
      ∃ t, findAllocation aid cm.allocations = some t ∧ t.live = true) :
    leavesUsablePtrsV2 cm (extractCallerMemory cm m) = true := by
  have found (id : AllocId) : findAllocation id m.allocations =
      (findAllocation id cm.allocations).map (fun c =>
        if Nat.beq id a.allocId then
          { a with bytes := a.bytes.take off ++ new ++
              a.bytes.drop (off + new.length) }
        else c) := by
    rw [hMem]; exact findAllocation_replace cm.allocations
  have self (c : Allocation) (hc : c ∈ cm.allocations) :
      findAllocation c.allocId cm.allocations = some c := by
    have := findAllocation_in_allocIdsValid [] cm.allocations []
      (fun _ h => by cases h) (fun _ h => by cases h) hCM c hc
    rw [List.nil_append] at this
    exact this
  have usable : ∀ x aid, AllocByte.init x (some aid) ∈ new →
      callerCanUseV2 (extractCallerMemory cm m).allocations aid = true := by
    intro x aid hx
    let ⟨t, ht, hLive⟩ := hNew x aid hx
    unfold callerCanUseV2
    change (Nat.beq aid 0 || match findAllocation aid
      (extractCallerAllocations m cm.allocations) with
      | some a => a.live | none => false) = true
    rw [findAllocation_extract, found, ht]
    dsimp only [Option.map, Option.getD]
    cases hi : Nat.beq aid a.allocId with
    | false => rw [ite_bool_false rfl, hLive, Bool.or_true]
    | true =>
      rw [Nat.eq_of_beq_eq_true hi, hFind] at ht
      cases ht
      rw [ite_bool_true rfl]
      dsimp only
      rw [hLive, Bool.or_true]
  refine leavesUsablePtrsV2_of_bytes fun b hb _ => ?_
  let ⟨c, hc, hEq⟩ := mem_extract hb
  subst hEq
  rw [found, self c hc]
  dsimp only [Option.map, Option.getD]
  cases hi : Nat.beq c.allocId a.allocId with
  | false =>
    rw [ite_bool_false rfl, self c hc]
    exact bytesGainUnusablePtrV2_self _ _
  | true =>
    rw [ite_bool_true rfl]
    dsimp only
    rw [hFind]
    exact bytesGainUnusablePtrV2_store usable off a.bytes

end Anneal.MirWp

end
