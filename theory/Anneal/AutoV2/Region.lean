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
public import Anneal.AutoV2.Bytes
public import Anneal.AutoV2.Lists
public import Anneal.AutoV2.Memory

public section

/-!
# Regions of allocations (`Anneal.AutoV2.Region`)

Facts about the bytes in a region of an allocation: which of them are
initialized, how the region is aligned, and that an integer can be loaded from
it.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

theorem getElem?_drop {α : Type} :
    ∀ (xs : List α) (off i : Nat),
      Trusted.MirSemantics.getElem? (xs.drop off) i =
        Trusted.MirSemantics.getElem? xs (off + i)
  | [], 0, _ => rfl
  | [], _ + 1, _ => rfl
  | _ :: _, 0, i => by rw [Nat.zero_add]; rfl
  | _ :: xs, off + 1, i => by
    rw [Nat.succ_add]
    exact getElem?_drop xs off i

theorem getElem?_take {α : Type} :
    ∀ (xs : List α) (n i : Nat), i < n →
      Trusted.MirSemantics.getElem? (xs.take n) i =
        Trusted.MirSemantics.getElem? xs i
  | [], 0, _, _ => rfl
  | [], _ + 1, _, _ => rfl
  | _ :: _, 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _ + 1, 0, _ => rfl
  | _ :: xs, n + 1, i + 1, h => getElem?_take xs n i (Nat.lt_of_succ_lt_succ h)

/-- `isSliceAllInit` on a prefix, pointwise. -/
theorem isSliceAllInit_take_iff :
    ∀ (bs : List AllocByte) (n : Nat), n ≤ bs.length →
      (isSliceAllInit (bs.take n) = true ↔ ∀ i, i < n → InitAt bs i)
  | _, 0, _ => ⟨fun _ i hi => absurd hi (Nat.not_lt_zero i), fun _ => rfl⟩
  | [], _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | .uninit :: _, n + 1, _ => by
    constructor
    · intro h
      injection h
    · intro h
      exact match h 0 (Nat.succ_pos n) with
      | ⟨_, _, hc⟩ => by injection hc with hc; injection hc
  | .init b p :: bs, n + 1, h => by
    have ih := isSliceAllInit_take_iff bs n (Nat.le_of_succ_le_succ h)
    refine ⟨fun hs i hi => ?_, fun hs => ?_⟩
    · cases i with
      | zero => exact ⟨b, p, rfl⟩
      | succ i =>
        exact ih.mp hs i (Nat.lt_of_succ_lt_succ hi)
    · exact ih.mpr (fun i hi => hs (i + 1) (Nat.succ_lt_succ hi))

theorem length_drop {α : Type} :
    ∀ (xs : List α) (n : Nat), (xs.drop n).length = xs.length - n
  | [], 0 => rfl
  | [], n + 1 => (Nat.zero_sub (n + 1)).symm
  | _ :: _, 0 => rfl
  | _ :: xs, n + 1 => by
    change (xs.drop n).length = (xs.length + 1) - (n + 1)
    rw [length_drop xs n, Nat.succ_sub_succ]

theorem le_sub_of_add_le {a b c : Nat} (h : a + b ≤ c) : b ≤ c - a := by
  have h' := Nat.sub_le_sub_right h a
  rw [Nat.add_comm a b, Nat.add_sub_cancel] at h'
  exact h'

/-- Length of an in-bounds byte window. -/
theorem length_window {α : Type} (xs : List α) {off n : Nat}
    (h : off + n ≤ xs.length) : ((xs.drop off).take n).length = n := by
  refine length_take_of_le _ n ?_
  rw [length_drop]
  exact le_sub_of_add_le h

/-- `isSliceAllInit` on a window, pointwise. -/
theorem isSliceAllInit_window_iff (bs : List AllocByte) {off n : Nat}
    (h : off + n ≤ bs.length) :
    isSliceAllInit ((bs.drop off).take n) = true ↔
      ∀ i, i < n → InitAt bs (off + i) := by
  have hLe : n ≤ (bs.drop off).length := by
    rw [length_drop]
    exact le_sub_of_add_le h
  refine (isSliceAllInit_take_iff (bs.drop off) n hLe).trans ⟨?_, ?_⟩
  · intro hs i hi
    exact (hs i hi).congr (getElem?_drop bs off i).symm
  · intro hs i hi
    exact (hs i hi).congr (getElem?_drop bs off i)

/-! ## Alignment -/

theorem isAligned_congr {a b : Allocation} (h : b.alignLog2 = a.alignLog2)
    (off al : Nat) : isAligned b off al = isAligned a off al := by
  unfold isAligned
  rw [h]

/-- `2 ^ al` divides `off`. -/
@[expose] def alignedTo (off al : Nat) : Bool :=
  Nat.beq (Nat.mod off (Nat.pow 2 al)) 0

theorem mod_add_of_mod_zero {a b k : Nat} (ha : Nat.mod a k = 0)
    (hb : Nat.mod b k = 0) : Nat.mod (a + b) k = 0 := by
  have h1 := nat_add_mod_mod a b k
  rw [hb, Nat.add_zero] at h1
  exact h1.symm.trans ha

/-- Alignment to a power of two implies alignment to every smaller one. -/
theorem alignedTo_mono {off al al' : Nat} (hAl : al' ≤ al)
    (h : alignedTo off al = true) : alignedTo off al' = true := by
  have h0 : Nat.mod off (Nat.pow 2 al) = 0 := nat_eq_of_beq h
  have hd : Nat.mod (Nat.pow 2 al) (Nat.pow 2 al') = 0 := by
    have he : al = al' + (al - al') := (Nat.add_sub_of_le hAl).symm
    rw [he, nat_pow_add]
    exact nat_mul_mod_right _ _
  have h1 := nat_mod_mod_of_dvd (a := off) hd
  rw [h0, nat_zero_mod] at h1
  unfold alignedTo
  rw [← h1]
  rfl

/-! ## Integer loads -/

theorem intLayout_size_pos (w : IntWidth) : 0 < (intLayout w).size := by
  cases w <;> decide

theorem checkValV2_int {sv : ScalarVal} {w : IntWidth} {s : Bool}
    (hw : sv.width = w) (hs : sv.signed = s) (hwf : sv.wf = true) :
    checkValV2 (.scalar sv) (.int w s) = true := by
  subst hw
  subst hs
  change checkVal (.scalar sv) (.int sv.width sv.signed) = true
  unfold checkVal Val.ty?
  dsimp only
  rw [hwf]
  change MirTy.beq (.int sv.width sv.signed) (.int sv.width sv.signed) = true
  exact Anneal.MirWp.mirTy_beq_refl _

/-! ## Valid references -/

/-- Types for which `refValidInMem` checks every thin reference in the same way
(`refValid_ptr`). Some enums have another check (`isKeyEnumReceiverV2`). -/
@[expose] def isThinShape : MirTy → Bool
  | .str | .fmtFormatter | .ref _ _ | .adtEnum _ _ => false
  | _ => true

/-- Whether a value of type `ty` lends memory besides its own: it is a view of a
byte slice, a pair of them, an iterator over such pairs, or a buffer whose
elements borrow bytes. The semantics also checks these loans, and the checker
supports none of them. -/
@[expose] noncomputable def lendsMore (ty : MirTy) : Bool :=
  isByteViewV2 ty || isBytePairV2 ty || isBufferCursorV2 ty ||
    isByteViewRefV2 (.ref .mut ty) || isByteViewRefV2 (.ref .shared ty) ||
    isBufferViewV2 ty

/-- The check of the value `v : ty` behind a thin reference. -/
@[expose] noncomputable def pointeeValid (m : MemoryState) (mu : Mutability)
    (aid : AllocId) (ty : MirTy) (v : Val) : Except FaultKind Unit :=
  if isByteViewV2 ty then
    match byteViewSliceV2 ty v with
    | none => .error .unsupported
    | some (mu', q, n) =>
      match sliceFromRawPartsCheck m (Mutability.beq mu' .mut) 1 0 q n with
      | .error _ => .error .unsupported
      | .ok _ => .ok ()
  else
    match keyBufferLoansV2 m ty v with
    | .error _ => .error .unsupported
    | .ok _ => recOwnedValidFromV2 m (Mutability.beq mu .mut) [aid] ty v

/-- What `lendsMore` excludes. -/
structure LendsNothing (ty : MirTy) : Prop where
  view : isByteViewV2 ty = false
  pair : isBytePairV2 ty = false
  cursor : isBufferCursorV2 ty = false
  viewRef : ∀ mu : Mutability, isByteViewRefV2 (.ref mu ty) = false
  buffers : isBufferViewV2 ty = false
  option : isSharedOptionV2 ty = false
  plan : isRemovalPlanV2 ty = false
  query : isSharedQueryEnv ty = false
  branch : isBranchEnvV2 ty = false
  factory : isLeafFactory ty = false
  mapper : isEntryMapperEnv ty = false

theorem lendsNothing {ty : MirTy} (h : lendsMore ty = false) :
    LendsNothing ty := by
  have h1 := bool_or_eq_false h
  have h2 := bool_or_eq_false h1.1
  have h3 := bool_or_eq_false h2.1
  have h4 := bool_or_eq_false h3.1
  have h5 := bool_or_eq_false h4.1
  have hRef : ∀ mu : Mutability, isByteViewRefV2 (.ref mu ty) = false := by
    intro mu
    cases mu with
    | shared => exact h2.2
    | «mut» => exact h3.2
  have b := h1.2
  unfold isBufferViewV2 at b
  -- The first six cases have their own branches in keyBufferLoansV2.
  -- The remaining cases all use the full buffer test.
  cases early : (isSharedOptionV2 ty || isRemovalPlanV2 ty ||
    isSharedQueryEnv ty || isBranchEnvV2 ty || isLeafFactory ty ||
    isEntryMapperEnv ty) with
  | true => rw [early] at b; cases b
  | false =>
    have mapper := bool_or_eq_false early
    have factory := bool_or_eq_false mapper.1
    have branch := bool_or_eq_false factory.1
    have query := bool_or_eq_false branch.1
    have plan := bool_or_eq_false query.1
    exact ⟨h5.1, h5.2, h4.2, hRef, h1.2, plan.1, plan.2, query.2, branch.2,
      factory.2, mapper.2⟩

theorem keyBufferLoans_none {ty : MirTy} (h : lendsMore ty = false)
    (m : MemoryState) (v : Val) : keyBufferLoansV2 m ty v = .ok [] := by
  have h := lendsNothing h
  unfold keyBufferLoansV2
  rw [h.option, h.pair, h.branch, h.mapper, h.factory, h.query, h.plan,
    h.buffers]
  rfl

/-- Without such loans, the owned buffers are all that is checked. -/
theorem pointeeValid_plain {ty : MirTy} (h : lendsMore ty = false)
    (m : MemoryState) (mu : Mutability) (aid : AllocId) (v : Val) :
    pointeeValid m mu aid ty v =
      recOwnedValidFromV2 m (Mutability.beq mu .mut) [aid] ty v := by
  unfold pointeeValid
  rw [(lendsNothing h).view, keyBufferLoans_none h]
  rfl

/-- The check of a thin reference. -/
theorem refValid_ptr {ty : MirTy} (hShape : isThinShape ty = true)
    (m : MemoryState) (mu : Mutability) (aid : AllocId) (o : UInt64)
    (w : IntWidth) :
    refValidInMem m mu ty (.ptr ⟨some aid, o, w⟩) =
      if unsupportedSizedRefV2 ty then
        refHolderValidV2 m mu ty ⟨some aid, o, w⟩
      else
        match layoutOfTyV2 ty with
        | none => .error .unsupported
        | some lay =>
          match findAllocation aid m.allocations with
          | none => .error (spanFaultV2 none o.toNat lay.size)
          | some a =>
            if !a.live || !isInBounds a o.toNat lay.size ||
                !isAligned a o.toNat lay.alignLog2 then
              .error (spanFaultV2 (some a) o.toNat lay.size)
            else if Mutability.beq mu .mut && Nat.blt 0 lay.size &&
                !Mutability.beq a.mutability .mut then
              .error .undefined
            else if tyContainsUnsafeCellOrAtomic ty then
              refPointeeBytesValidV2 m (Mutability.beq mu .mut) [aid] ty
                ((a.bytes.drop o.toNat).take lay.size)
            else
              match decodeValV2 profileV2TargetEndian ty
                  ((a.bytes.drop o.toNat).take lay.size) with
              | .ok (some v) => pointeeValid m mu aid ty v
              | .ok none => .error .undefined
              | .error k => .error k := by
  cases ty with
  | str | fmtFormatter | ref _ _ | adtEnum _ _ => injection hShape
  | _ => rfl

end Anneal.AutoV2
