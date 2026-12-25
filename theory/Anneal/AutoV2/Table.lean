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
public import Anneal.AutoV2.Pointee
public import Anneal.AutoV2.Load

public section

/-!
# Constant tables (`Anneal.AutoV2.Table`)

A body can read a constant array without a bounds check, and use what it reads
as the next index. This is safe only because of the numbers in the array. The
checker computes the least and the greatest of them (`scan`) and keeps both
with the reference to the array. They stay true because the frame cannot write
the array.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- The unsigned integer of width `w` at the start of `bs`. -/
@[expose] noncomputable def intAt (w : IntWidth) (bs : List AllocByte) :
    Option Nat :=
  match decodeValV2 profileV2TargetEndian (.int w false)
      (bs.take (intLayout w).size) with
  | .ok (some (.scalar sv)) => some sv.bits.toNat
  | _ => none

/-- The least and the greatest of `lo`, `hi` and the `n` integers at the start
of `bs`. -/
@[expose] noncomputable def scan (w : IntWidth) : Nat → List AllocByte →
    Nat → Nat → Option (Nat × Nat)
  | 0, _, lo, hi => some (lo, hi)
  | n + 1, bs, lo, hi =>
    match intAt w bs with
    | none => none
    | some x =>
      match Nat.ble x lo, Nat.ble hi x with
      | true, true => scan w n (bs.drop (intLayout w).size) x x
      | true, false => scan w n (bs.drop (intLayout w).size) x hi
      | false, true => scan w n (bs.drop (intLayout w).size) lo x
      | false, false => scan w n (bs.drop (intLayout w).size) lo hi

/-- `n` integers of width `w` at `p`, which the frame may not write, are
between `lo` and `hi`. -/
@[expose] def TableAt (W : WriteSet) (B : MemoryState) (w : IntWidth)
    (p : PtrVal) (lo hi n : Nat) : Prop :=
  ∃ aid a, p.allocId = some aid ∧ look B aid = some a ∧
    ∀ i, i < n →
      (∀ j, j < (intLayout w).size →
        ¬ W aid (p.offsetBytes.toNat + i * (intLayout w).size + j)) ∧
      ∃ x, intAt w ((a.bytes.drop p.offsetBytes.toNat).drop
          (i * (intLayout w).size)) = some x ∧ lo ≤ x ∧ x ≤ hi

/-- `v`, of type `ty`, is a shared reference to `n` unsigned integers that the
frame may not write, each between `lo` and `hi`. -/
inductive Table (W : WriteSet) (B : MemoryState) (lo hi : Nat) :
    MirTy → Val → Nat → Prop
  | one {w : IntWidth} {p : PtrVal} (h : TableAt W B w p lo hi 1) :
    Table W B lo hi (.ref .shared (.int w false)) (.ptr p) 1
  | array {w : IntWidth} {n : Nat} {p : PtrVal}
    (h : TableAt W B w p lo hi n) :
    Table W B lo hi (.ref .shared (.array (.int w false) n)) (.ptr p) n
  | slice {w : IntWidth} {p : PtrVal} {len : UInt64}
    (h : TableAt W B w p lo hi len.toNat) :
    Table W B lo hi (.ref .shared (.slice (.int w false))) (.slicePtr p len)
      len.toNat

theorem scan_ok {w : IntWidth} : ∀ {n : Nat} {bs : List AllocByte}
    {lo hi lo' hi' : Nat}, scan w n bs lo hi = some (lo', hi') →
    lo' ≤ lo ∧ hi ≤ hi' ∧ ∀ i, i < n →
      ∃ x, intAt w (bs.drop (i * (intLayout w).size)) = some x ∧
        lo' ≤ x ∧ x ≤ hi'
  | 0, _, _, _, _, _, h => by
    injection h with h
    injection h with h1 h2
    subst h1
    subst h2
    exact ⟨Nat.le_refl _, Nat.le_refl _, fun i hi =>
      absurd hi (Nat.not_lt_zero i)⟩
  | n + 1, bs, lo, hi, lo', hi', h => by
    unfold scan at h
    cases hx : intAt w bs with
    | none => rw [hx] at h; injection h
    | some x =>
      rw [hx] at h
      dsimp only at h
      have hRest : ∀ {l u : Nat}, l ≤ lo → hi ≤ u → l ≤ x → x ≤ u →
          scan w n (bs.drop (intLayout w).size) l u = some (lo', hi') →
          lo' ≤ lo ∧ hi ≤ hi' ∧ ∀ i, i < n + 1 →
            ∃ x, intAt w (bs.drop (i * (intLayout w).size)) = some x ∧
              lo' ≤ x ∧ x ≤ hi' := by
        intro l u h1 h2 h3 h4 hs
        exact match scan_ok hs with
        | ⟨g1, g2, g3⟩ => by
          refine ⟨Nat.le_trans g1 h1, Nat.le_trans h2 g2, fun i hi => ?_⟩
          cases i with
          | zero =>
            rw [Nat.zero_mul]
            exact ⟨x, hx, Nat.le_trans g1 h3, Nat.le_trans h4 g2⟩
          | succ i =>
            have := g3 i (Nat.lt_of_succ_lt_succ hi)
            rw [drop_drop] at this
            rw [Nat.succ_mul, Nat.add_comm]
            exact this
      cases h1 : Nat.ble x lo with
      | true =>
        have g1 := (nat_ble_iff _ _).mp h1
        cases h2 : Nat.ble hi x with
        | true =>
          rw [h1, h2] at h
          exact hRest g1 ((nat_ble_iff _ _).mp h2) (Nat.le_refl _)
            (Nat.le_refl _) h
        | false =>
          rw [h1, h2] at h
          exact hRest g1 (Nat.le_refl _) (Nat.le_refl _)
            (Nat.le_of_lt ((nat_ble_false_iff _ _).mp h2)) h
      | false =>
        have g1 := Nat.le_of_lt ((nat_ble_false_iff _ _).mp h1)
        cases h2 : Nat.ble hi x with
        | true =>
          rw [h1, h2] at h
          exact hRest (Nat.le_refl _) ((nat_ble_iff _ _).mp h2) g1
            (Nat.le_refl _) h
        | false =>
          rw [h1, h2] at h
          exact hRest (Nat.le_refl _) (Nat.le_refl _) g1
            (Nat.le_of_lt ((nat_ble_false_iff _ _).mp h2)) h

theorem intAt_inv {w : IntWidth} {bs : List AllocByte} {x : Nat}
    (h : intAt w bs = some x) : ∃ sv, decodeValV2 profileV2TargetEndian
      (.int w false) (bs.take (intLayout w).size) = .ok (some (.scalar sv)) ∧
      sv.bits.toNat = x := by
  unfold intAt at h
  cases hd : decodeValV2 profileV2TargetEndian (.int w false)
      (bs.take (intLayout w).size) with
  | error k => rw [hd] at h; injection h
  | ok o =>
    rw [hd] at h
    cases o with
    | none => injection h
    | some v =>
      cases v with
      | scalar sv =>
        injection h with h
        exact ⟨sv, rfl, h⟩
      | _ => injection h

section
variable {W W' : WriteSet} {B m : MemoryState} {w : IntWidth} {p : PtrVal}
  {lo hi n : Nat}

/-- A table stays one if the snapshot grows. -/
theorem TableAt.ext (h : TableAt W B w p lo hi n) (hExt : MemExt W B m) :
    TableAt W m w p lo hi n := by
  exact match h with
  | ⟨aid, a, hq, ha, hAll⟩ => by
    exact match hExt.keep aid a ha with
    | ⟨b, hb, hEv⟩ => by
      refine ⟨aid, b, hq, hb, fun i hi' => ?_⟩
      exact match hAll i hi' with
      | ⟨hW, x, hx, h1, h2⟩ => by
        refine ⟨hW, x, ?_, h1, h2⟩
        unfold intAt
        rw [hEv.window p.offsetBytes.toNat (i * (intLayout w).size)
          (intLayout w).size hW]
        exact hx

/-- An element of a table is a table with one element. -/
theorem TableAt.elem (h : TableAt W B w p lo hi n) {i : Nat} (hi' : i < n)
    {q : PtrVal} (hq : q.allocId = p.allocId)
    (ho : q.offsetBytes.toNat =
      p.offsetBytes.toNat + i * (intLayout w).size) :
    TableAt W B w q lo hi 1 := by
  exact match h with
  | ⟨aid, a, hp, ha, hAll⟩ => by
    refine ⟨aid, a, hq.trans hp, ha, fun j hj => ?_⟩
    have hz : j = 0 := Nat.le_zero.mp (Nat.le_of_lt_succ hj)
    subst hz
    rw [ho, Nat.zero_mul, Nat.add_zero, ← drop_drop]
    exact hAll i hi'

theorem Table.ext {ty : MirTy} {v : Val} (h : Table W B lo hi ty v n)
    (hExt : MemExt W B m) : Table W m lo hi ty v n := by
  cases h with
  | one h => exact .one (h.ext hExt)
  | array h => exact .array (h.ext hExt)
  | slice h => exact .slice (h.ext hExt)

/-- Reading an element of a table. -/
theorem TableAt.load (h : TableAt W B w p lo hi n) (hExt : MemExt W B m)
    {aid : AllocId} {mu : Bool} {i : Nat} (hi' : i < n)
    (hq : p.allocId = some aid)
    (hP : PointsTo m W' mu (.int w false) aid
      (p.offsetBytes.toNat + i * (intLayout w).size)) :
    ∃ bits, loadIndirectV2 m (.int w false)
        ⟨aid, p.offsetBytes.toNat + i * (intLayout w).size⟩ =
          .ok (some (.scalar ⟨w, false, bits⟩)) ∧
      checkValV2 (.scalar ⟨w, false, bits⟩) (.int w false) = true ∧
      lo ≤ bits.toNat ∧ bits.toNat ≤ hi := by
  exact match h, hP.load rfl, hP.alloc with
  | ⟨aid', a, hq', ha, hAll⟩, ⟨v, hv, hc⟩, ⟨b, lay, hLay, _, hb, hl, _, hal,
      hIn⟩ => by
    rw [hq] at hq'
    injection hq' with hq'
    subst hq'
    have hLay' : lay = intLayout w := by
      injection hLay with hLay
      exact hLay.symm
    subst hLay'
    exact match hExt.keep aid a ha, hAll i hi' with
    | ⟨b', hb', hEv⟩, ⟨hW, x, hx, h1, h2⟩ => by
      rw [hb] at hb'
      injection hb' with hb'
      subst hb'
      exact match intAt_inv hx with
      | ⟨sv, hsv, hBits⟩ => by
        have hSame := hEv.window p.offsetBytes.toNat
          (i * (intLayout w).size) (intLayout w).size hW
        have hLoad : loadIndirectV2 m (.int w false)
            ⟨aid, p.offsetBytes.toNat + i * (intLayout w).size⟩ =
              .ok (some (.scalar sv)) := by
          unfold loadIndirectV2
          rw [hLay]
          dsimp only
          rw [readBytes_ok hb hl hal hIn]
          dsimp only
          rw [← drop_drop, hSame]
          exact hsv
        rw [hLoad] at hv
        injection hv with hv
        injection hv with hv
        subst hv
        exact match int_check_inv hc with
        | ⟨bits, he, _⟩ => by
          injection he with he
          subst he
          subst hBits
          exact ⟨bits, hLoad, hc, h1, h2⟩

end

end Anneal.AutoV2
