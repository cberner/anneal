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
public import Anneal.AutoV2.Cell
public import Anneal.AutoV2.Frame

public section

/-!
# References to locals in memory (`Anneal.AutoV2.CellRef`)

A local whose address was taken lives in an allocation that `SlotOk` describes
by its value. The lemmas here restate that as `PointsTo` and `SliceTo`, so that
reads through a reference and reads of the local itself share their proofs.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- Only integers. -/
@[expose] def flatLeaves : List (Nat × Leaf) → Bool
  | [] => true
  | (_, .ints _ _) :: ls => flatLeaves ls
  | (_, .vec _ _) :: _ | (_, .other _ _ _) :: _ => false

theorem flat_mem : ∀ {ls : List (Nat × Leaf)} {q : Nat × Leaf},
    flatLeaves ls = true → q ∈ ls → ∃ d n al, q = (d, .ints n al)
  | [], _, _, h => by cases h
  | (d, .ints n al) :: ls, q, hf, h => by
    cases h with
    | head => exact ⟨d, n, al, rfl⟩
    | tail _ h => exact flat_mem (ls := ls) hf h
  | (_, .vec _ _) :: _, _, hf, _ => by injection hf
  | (_, .other _ _ _) :: _, _, hf, _ => by injection hf

/-- Integers own nothing. -/
theorem bufWalk_flat (m : MemoryState) (mu : Bool) (bs : List AllocByte) :
    ∀ {ls : List (Nat × Leaf)} (vis : List AllocId), flatLeaves ls = true →
      bufWalk m mu bs vis ls = .ok vis
  | [], _, _ => rfl
  | (_, .ints _ _) :: ls, vis, h => bufWalk_flat m mu bs (ls := ls) vis h
  | (_, .vec _ _) :: _, _, h => by injection h
  | (_, .other _ _ _) :: _, _, h => by injection h

section
variable {W : WriteSet} {B : MemoryState} {tys : List MirTy}
  {ls : List LocalSlot} {m : MemoryState}

/-- A shared reference to a local in memory points to a valid value. -/
theorem cell_pointsTo {W' : WriteSet} {ty : MirTy} {a : AV} {sl : LocalSlot}
    {lay : LayoutData} {lv : List (Nat × Leaf)}
    (hp : pointeeLeaves ty = some (lay, lv)) (hk : flatLeaves lv = true)
    (h : SlotOk W B tys ls m ty (.cell a) sl) :
    ∃ aid, sl = .indirect ⟨aid, 0⟩ ∧ PointsTo m W' false ty aid 0 := by
  exact match h with
  | ⟨_, aid, al, lay', u, hsl, hal, h1, h2, h3, h4, h5, h6, _⟩ => by
    have hInv := pointeeLeaves_inv hp
    rw [hInv.1] at h3
    injection h3 with h3
    subst h3
    have hWin : (al.bytes.drop 0).take lay.size = al.bytes := by
      rw [← h5]
      exact take_length al.bytes
    have hIn : 0 + lay.size ≤ al.bytes.length := by
      rw [Nat.zero_add, h5]
      exact Nat.le_refl _
    have hDec := decode_leaves m false
      al.bytes ty 0 lv lay u hInv.2.1 hInv.1 hIn (by rw [hWin]; exact h6)
    exact ⟨aid, hsl, al, lay, lv, [aid], hp, hal, h1,
      fun hc => (by injection hc), isAligned_zero h4, hIn, hDec.1,
      bufWalk_flat m false _ [aid] hk, fun p hp => by
        exact match flat_mem hk hp with
        | ⟨d, n, al', he⟩ => by
          subst he
          exact fun hc => (by injection hc)⟩

/-- A valid reference to an array is a valid slice. -/
theorem PointsTo.toSlice {mu : Bool} {w : IntWidth} {s : Bool} {n : Nat}
    {aid : AllocId} {o : UInt64}
    (h : PointsTo m W mu (.array (.int w s) n) aid o.toNat)
    (hSz : n * (intLayout w).size < isizeMaxBytes)
    (hN : (UInt64.ofNat n).toNat = n) :
    SliceTo m W mu w ⟨some aid, o, .isize⟩ (UInt64.ofNat n) := by
  exact match h with
  | ⟨a, lay, lv, vis, hp, ha, hl, hm, hal, hb, hLeaf, _, hAcc⟩ => by
    have hInv := pointeeLeaves_inv hp
    have hLay := hInv.1
    have hLs := hInv.2.1
    injection hLay with hLay
    injection hLs with hLs
    subst hLay
    subst hLs
    have hBytes := hLeaf _ (.head _)
    refine ⟨rfl, ?_, .inr ⟨aid, a, rfl, ha, hl, fun hmu _ => hm hmu, hal,
      ?_, ?_, ?_⟩⟩
    · rw [hN]; exact hSz
    · rw [hN]; exact hb
    · intro i hi
      rw [hN] at hi
      refine (hBytes.2 i hi).congr ?_
      rw [Nat.zero_add]
      exact (getElem?_drop a.bytes o.toNat i).symm
    · intro hmu i hi
      rw [hN] at hi
      exact hAcc _ (.head _) hmu i hi

/-- A local array in memory is a valid slice. -/
theorem cell_sliceTo {W' : WriteSet} {w : IntWidth} {s : Bool} {n : Nat}
    {a : AV} {sl : LocalSlot} {mu : Bool}
    (hW : mu = true → ∀ aid i, W' aid i)
    (hB : isBorrowable (.array (.int w s) n) = true)
    (h : SlotOk W B tys ls m (.array (.int w s) n) (.cell a) sl) :
    n < Nat.pow 2 64 ∧ ∃ aid, sl = .indirect ⟨aid, 0⟩ ∧
      SliceTo m W' mu w ⟨some aid, 0, .isize⟩
        (UInt64.ofNat n) := by
  exact match h, isBorrowable_inv hB with
  | ⟨_, aid, al, lay', u, hsl, hal, h1, h2, h3, h4, h5, h6, _⟩,
    ⟨_, _, _, lay, hLay, hSz⟩ => by
    rw [hLay] at h3
    injection h3 with h3
    subst h3
    injection hLay with hLay
    subst hLay
    have hPos : 0 < (intLayout w).size := by cases w <;> decide
    have hLt : n < Nat.pow 2 64 := by
      refine Nat.lt_of_le_of_lt ?_ (Nat.lt_trans hSz (by decide))
      have h := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hPos)
      rw [Nat.mul_one] at h
      exact h
    have hN : (UInt64.ofNat n).toNat = n := Nat.mod_eq_of_lt hLt
    have h5 : al.bytes.length = n * (intLayout w).size := h5
    have hWin : (al.bytes.drop 0).take (n * (intLayout w).size) =
        al.bytes := by
      rw [← h5]
      exact take_length al.bytes
    have hIn : 0 + n * (intLayout w).size ≤ al.bytes.length := by
      rw [Nat.zero_add, h5]
      exact Nat.le_refl _
    have hDec := decode_leaves m false
      al.bytes (.array (.int w s) n) 0 _ _ u rfl rfl hIn
      (by rw [hWin]; exact h6)
    have hBytes := hDec.1 _ (.head _)
    refine ⟨hLt, aid, hsl, rfl, ?_, .inr ⟨aid, al, rfl, hal, h1,
      fun _ _ => h2, isAligned_zero h4, ?_, ?_, fun hmu i _ => hW hmu aid _⟩⟩
    · rw [hN]; exact hSz
    · rw [hN]; exact hIn
    · rw [hN]; exact hBytes.2

end

end Anneal.AutoV2
