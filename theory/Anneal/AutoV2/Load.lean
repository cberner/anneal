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
public import Anneal.AutoV2.Region
public import Anneal.AutoV2.Leaves
public import Anneal.AutoV2.Buffer
public import Anneal.AutoV2.Pointee
public import Anneal.AutoV2.Values

public section

/-!
# Loads through valid references (`Anneal.AutoV2.Load`)

A valid reference to plain data can be loaded, and the result is a
valid value of the pointee type (`PointsTo.load`). `PointsTo.elem` turns a
reference to an array into references to its elements.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- Integers, `bool`, `char`, arrays of integers, and structs of these, up to
nesting depth `n`. Values of these types can be copied out of memory, and
`checkValV2` alone makes them valid. -/
@[expose] noncomputable def copyDataAt : Nat → MirTy → Bool
  | 0, _ => false
  | n + 1, ty =>
    match ty with
    | .int _ _ | .bool | .char => true
    | .array (.int _ _) _ => true
    | .struct_ l fs => !isString l && fs.all (copyDataAt n)
    | _ => false

/-- `copyDataAt` for the depth that the checker supports. -/
@[expose] noncomputable def isCopyData (ty : MirTy) : Bool :=
  copyDataAt tyDepth ty

theorem tuple_val_inv {v : Val} {l : StructLayout} {fs : List MirTy}
    (h : checkValV2 v (.struct_ l fs) = true) :
    ∃ vs, v = .tuple vs ∧ checkValV2List vs fs = true := by
  cases v with
  | tuple vs => exact ⟨vs, rfl, h⟩
  | boxPtr p l => cases l <;> injection h
  | optionVal o => cases o <;> injection h
  | _ => injection h

theorem valOk_of_copyDataAt (m : MemoryState) (W : WriteSet) : ∀ {n : Nat}
    {ty : MirTy} {v : Val}, copyDataAt n ty = true → checkValV2 v ty = true →
      ValOk m W ty v := by
  intro n
  induction n with
  | zero => intro ty v h _; injection h
  | succ n ih =>
    have hList : ∀ {tys : List MirTy} {vs : List Val},
        tys.all (copyDataAt n) = true → checkValV2List vs tys = true →
          ValsOk m W tys vs := by
      intro tys
      induction tys with
      | nil =>
        intro vs _ h
        cases vs with
        | nil => exact trivial
        | cons v vs => injection h
      | cons ty tys ihs =>
        intro vs hd h
        cases vs with
        | nil => injection h
        | cons v vs =>
          have hd' : (copyDataAt n ty && tys.all (copyDataAt n)) = true := hd
          exact ⟨ih (bool_and_left hd') (bool_and_left h),
            ihs (bool_and_right hd') (bool_and_right h)⟩
    intro ty v hd h
    cases ty with
    | int w s => exact .plain rfl h
    | bool => exact .plain rfl h
    | char => exact .plain rfl h
    | array e k =>
      cases e with
      | int w s => exact .plain rfl h
      | _ => injection hd
    | struct_ l fs =>
      exact match tuple_val_inv h with
      | ⟨vs, hv, hc⟩ => by
        subst hv
        exact .struct_ (hList (bool_and_right hd) hc)
    | _ => injection hd

/-- A well-typed value of plain integer data is valid in every memory. -/
theorem valOk_of_copyData (m : MemoryState) (W : WriteSet) {ty : MirTy}
    {v : Val}
    (hd : isCopyData ty = true) (h : checkValV2 v ty = true) : ValOk m W ty v :=
  valOk_of_copyDataAt m W hd h

theorem known_fieldLeaves {p : MirTy → Bool}
    {leaves : Nat → MirTy → Option (List (Nat × Leaf))}
    (hL : ∀ {ty : MirTy} {d : Nat} {ls : List (Nat × Leaf)}, p ty = true →
      leaves d ty = some ls → knownLeaves ls = true) :
    ∀ {tys : List MirTy} {offs : List Nat} {d sz : Nat}
      {ls : List (Nat × Leaf)}, tys.all p = true →
      fieldLeaves leaves d sz offs tys = some ls → knownLeaves ls = true
  | [], [], _, _, _, _, h => by
    injection h with h
    subst h
    rfl
  | [], _ :: _, _, _, _, _, h => by injection h
  | _ :: _, [], _, _, _, _, h => by injection h
  | ty :: tys, off :: offs, d, sz, ls, hp, h => by
    unfold fieldLeaves at h
    cases h1 : layoutOfTyV2 ty with
    | none => rw [h1] at h; injection h
    | some fl =>
      rw [h1] at h
      dsimp only at h
      cases h2 : Nat.ble (off + fl.size) sz with
      | false => rw [h2] at h; injection h
      | true =>
        rw [h2] at h
        cases h3 : leaves (d + off) ty with
        | none => rw [h3] at h; injection h
        | some xs =>
          rw [h3] at h
          cases h4 : fieldLeaves leaves d sz offs tys with
          | none => rw [h4] at h; injection h
          | some ys =>
            rw [h4] at h
            injection h with h
            subst h
            exact knownLeaves_of_append (hL (bool_and_left hp) h3)
              (known_fieldLeaves hL (bool_and_right hp) h4)

theorem known_of_copyDataAt : ∀ {k n : Nat} {ty : MirTy} {d : Nat}
    {ls : List (Nat × Leaf)}, copyDataAt n ty = true →
      leavesAt k d ty = some ls → knownLeaves ls = true := by
  intro k
  induction k with
  | zero => intro n ty d ls _ h; injection h
  | succ k ih =>
    intro n ty d ls hd h
    cases n with
    | zero => injection hd
    | succ n =>
      cases ty with
      | int w s =>
        injection h with h
        subst h
        rfl
      | bool =>
        injection h with h
        subst h
        rfl
      | char =>
        injection h with h
        subst h
        rfl
      | array e j =>
        cases e with
        | int w s =>
          injection h with h
          subst h
          rfl
        | _ => injection hd
      | struct_ l fs =>
        unfold leavesAt at h
        dsimp only at h
        rw [bool_not_true_eq_false (bool_and_left hd)] at h
        cases h1 : layoutOfTyV2 (.struct_ l fs) with
        | none => rw [h1] at h; injection h
        | some lay =>
          rw [h1] at h
          exact known_fieldLeaves ih (bool_and_right hd) h
      | _ => injection hd

/-- `readBytes` on a live, aligned, in-bounds window. -/
theorem readBytes_ok {m : MemoryState} {aid : AllocId} {a : Allocation}
    {off n al : Nat} (ha : look m aid = some a) (hl : a.live = true)
    (hal : isAligned a off al = true) (hb : off + n ≤ a.bytes.length) :
    readBytes m ⟨aid, off⟩ n al = .ok ((a.bytes.drop off).take n) := by
  have hf : findAllocation aid m.allocations = some a := ha
  have hIB : isInBounds a off n = true := nat_ble_true hb
  unfold readBytes
  dsimp only
  rw [hf]
  dsimp only
  rw [hal, hl, hIB]
  cases hz : Nat.beq n 0 with
  | true =>
    rw [nat_eq_of_beq hz]
    rfl
  | false => rfl

/-- A valid reference to plain integer data can be loaded. -/
theorem PointsTo.load {m : MemoryState} {W : WriteSet} {mu : Bool}
    {ty : MirTy} {aid : AllocId} {off : Nat} (h : PointsTo m W mu ty aid off)
    (hd : isCopyData ty = true) :
    ∃ v, loadIndirectV2 m ty ⟨aid, off⟩ = .ok (some v) ∧
      checkValV2 v ty = true := by
  exact match h with
  | ⟨a, lay, ls, vis, hp, ha, hl, _, hal, hb, hLeaf, _, _⟩ => by
    exact match pointeeLeaves_inv hp with
    | ⟨hLay, hLs, _, _, _, _⟩ => by
      have hIn : 0 + lay.size ≤ (a.bytes.drop off).length := by
        rw [Nat.zero_add, length_drop]
        exact le_sub_of_add_le hb
      exact match leaves_decode (a.bytes.drop off) ty 0 ls lay hLs hLay hIn
          hLeaf with
      | ⟨v, hv, hc⟩ => by
        refine ⟨v, ?_, hc (known_of_copyDataAt hd hLs)⟩
        unfold loadIndirectV2
        rw [hLay]
        dsimp only
        rw [readBytes_ok ha hl hal hb]
        exact hv

/-- What the bounds checks of a dereference need. -/
theorem PointsTo.alloc {m : MemoryState} {W : WriteSet} {mu : Bool}
    {ty : MirTy} {aid : AllocId} {off : Nat} (h : PointsTo m W mu ty aid off) :
    ∃ a lay, layoutOfTyV2 ty = some lay ∧ 0 < lay.size ∧
      look m aid = some a ∧ a.live = true ∧
      (mu = true → a.mutability = .mut) ∧
      isAligned a off lay.alignLog2 = true ∧
      off + lay.size ≤ a.bytes.length := by
  exact match h with
  | ⟨a, lay, ls, vis, hp, ha, hl, hm, hal, hb, _, _, _⟩ => by
    have hi := pointeeLeaves_inv hp
    exact ⟨a, lay, hi.1, hi.2.2.1, ha, hl, hm, hal, hb⟩

/-! ## Array elements -/

theorem pointeeLeaves_int (w : IntWidth) (s : Bool) :
    pointeeLeaves (.int w s) = some (intLayout w,
      [(0, .ints (intLayout w).size (intLayout w).alignLog2)]) := by
  cases w <;> cases s <;> rfl

theorem mul_add_le_mul {i n k : Nat} (h : i < n) : i * k + k ≤ n * k := by
  have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at this
  exact this

theorem intSize_dvd (w : IntWidth) (i : Nat) :
    alignedTo (i * (intLayout w).size) (intLayout w).alignLog2 = true := by
  have h : Nat.mod (intLayout w).size (Nat.pow 2 (intLayout w).alignLog2) =
      0 := by cases w <;> rfl
  have h2 : Nat.pow 2 (intLayout w).alignLog2 = (intLayout w).size := by
    cases w <;> rfl
  unfold alignedTo
  rw [h2]
  rw [nat_mul_mod_left]
  rfl

/-- An element of an array behind a valid reference. -/
theorem PointsTo.elem {m : MemoryState} {W : WriteSet} {mu : Bool}
    {w : IntWidth} {s : Bool} {n i : Nat} {aid : AllocId} {off : Nat}
    (h : PointsTo m W mu (.array (.int w s) n) aid off) (hi : i < n) :
    PointsTo m W mu (.int w s) aid (off + i * (intLayout w).size) := by
  exact match h with
  | ⟨a, lay, ls, vis, hp, ha, hl, hm, hal, hb, hLeaf, _, hAcc⟩ => by
    have hInv := pointeeLeaves_inv hp
    have hLay := hInv.1
    have hLs := hInv.2.1
    injection hLay with hLay
    injection hLs with hLs
    subst hLay
    subst hLs
    have hle : i * (intLayout w).size + (intLayout w).size ≤
        n * (intLayout w).size := mul_add_le_mul hi
    have hB : off + i * (intLayout w).size + (intLayout w).size ≤
        a.bytes.length := by
      rw [Nat.add_assoc]
      exact Nat.le_trans (Nat.add_le_add_left hle off) hb
    refine ⟨a, intLayout w, _, [aid], pointeeLeaves_int w s, ha, hl, hm,
      isAligned_add hal (Nat.le_refl _) (intSize_dvd w i), hB, ?_, rfl, ?_⟩
    · intro p hp
      cases hp with
      | tail _ h => cases h
      | head =>
        have h1 := hLeaf _ (.head _)
        refine ⟨?_, fun j hj => ?_⟩
        · rw [Nat.zero_add, length_drop]
          exact le_sub_of_add_le hB
        · refine (h1.2 (i * (intLayout w).size + j)
            (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hle)).congr ?_
          rw [getElem?_drop, getElem?_drop, Nat.zero_add, Nat.zero_add,
            Nat.add_assoc]
    · intro p hp
      cases hp with
      | tail _ h => cases h
      | head =>
        intro hmu j hj
        have h1 := hAcc _ (.head _) hmu (i * (intLayout w).size + j)
          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hle)
        rw [Nat.add_zero] at h1
        rw [Nat.add_zero]
        rw [Nat.add_assoc]
        exact h1

/-- An element of a slice behind a valid reference. -/
theorem SliceTo.elem {m : MemoryState} {W : WriteSet} {mu : Bool}
    {w : IntWidth} {q : PtrVal} {len : UInt64} {i : Nat}
    (hS : SliceTo m W mu w q len) (hi : i < len.toNat) (s : Bool) :
    ∃ aid, q.allocId = some aid ∧ PointsTo m W mu (.int w s) aid
      (q.offsetBytes.toNat + i * (intLayout w).size) := by
  exact match hS with
  | ⟨_, _, .inl ⟨_, h0, _⟩⟩ => by
    rw [h0] at hi
    exact absurd hi (Nat.not_lt_zero _)
  | ⟨_, _, .inr ⟨aid, a, hq, ha, hLive, hMut, hAl, hIn, hInit, hWr⟩⟩ => by
    have hle : i * (intLayout w).size + (intLayout w).size ≤
        len.toNat * (intLayout w).size := mul_add_le_mul hi
    have hB : q.offsetBytes.toNat + i * (intLayout w).size +
        (intLayout w).size ≤ a.bytes.length := by
      rw [Nat.add_assoc]
      exact Nat.le_trans (Nat.add_le_add_left hle _) hIn
    refine ⟨aid, hq, a, intLayout w, _, [aid], pointeeLeaves_int w s, ha,
      hLive, fun h => hMut h (Nat.lt_of_le_of_lt (Nat.zero_le i) hi),
      isAligned_add hAl (Nat.le_refl _) (intSize_dvd w i), hB, ?_, rfl, ?_⟩
    · intro p hp
      cases hp with
      | tail _ h => cases h
      | head =>
        refine ⟨?_, fun j hj => ?_⟩
        · rw [Nat.zero_add, length_drop]
          exact le_sub_of_add_le hB
        · refine (hInit (i * (intLayout w).size + j)
            (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hle)).congr ?_
          rw [getElem?_drop, Nat.zero_add, Nat.add_assoc]
    · intro p hp
      cases hp with
      | tail _ h => cases h
      | head =>
        intro hmu j hj
        rw [Nat.add_zero, Nat.add_assoc]
        exact hWr hmu _
          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hle)

end Anneal.AutoV2
