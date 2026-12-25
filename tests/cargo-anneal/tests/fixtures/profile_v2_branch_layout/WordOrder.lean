-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Decode
import Anneal.MirWp.Scalars
import Anneal.InitLemmas

/-!
# Numeric ordering of serialized keys

Injectivity gives the byte equality needed for exact replacement.
For keys of length eight the length marker adds the same constant
to both ranks. Discharge the two MIR postconditions on readable
slices with the resulting order.
-/

namespace WordOrder
open Spec Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp

private theorem positive (xs : Bytes) : 0 < rank xs := by
  induction xs with
  | nil => exact Nat.zero_lt_succ _
  | cons b xs ih =>
    exact Nat.lt_of_lt_of_le (Nat.mul_pos (by decide : 0 < 256) ih)
      (Nat.le_add_left _ _)

private theorem large (x : BitVec 8) (xs : Bytes) : 1 < rank (x :: xs) := by
  have bound := Nat.mul_le_mul_left 256 (positive xs)
  exact Nat.lt_of_lt_of_le (by decide : 1 < 256 * 1)
    (Nat.le_trans bound (Nat.le_add_left _ _))

-- Extracting the low byte and dividing by 256 recovers the head and
-- tail even when the final data byte is zero.
private theorem injective {xs ys : Bytes} (eq : rank xs = rank ys) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact False.elim (Nat.ne_of_lt (large y ys) eq)
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim (Nat.ne_of_lt (large x xs) eq.symm)
    | cons y ys =>
      have a := Decode.split (k := 256) (y := rank xs) x.isLt
      have b := Decode.split (k := 256) (y := rank ys) y.isLt
      have head := bitVec_eq_of_toNat_eq (a.1.symm.trans
        ((congrArg (fun n => n % 256) eq).trans b.1))
      have tail := ih (a.2.symm.trans
        ((congrArg (fun n => n / 256) eq).trans b.2))
      rw [head, tail]

theorem total (c : Config) : KeyOrder (wordKeys c) compareWords := by
  refine ⟨fun _ _ _ => Nat.lt_trans, ?_, ?_, ?_⟩
  · intro a b
    change compareWords a b = .less ↔ rank a < rank b
    unfold compareWords
    split
    · exact ⟨fun _ => by assumption, fun _ => rfl⟩
    · rename_i h
      refine ⟨?_, fun lt => False.elim (h lt)⟩
      split <;> intro he <;> cases he
  · intro a b
    constructor
    · intro h
      unfold compareWords at h
      split at h
      · cases h
      · split at h
        · exact injective (by assumption)
        · cases h
    · intro he
      subst b
      unfold compareWords
      rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
  · intro a b
    change compareWords a b = .greater ↔ rank b < rank a
    unfold compareWords
    constructor
    · intro he
      split at he
      · cases he
      · rename_i h
        split at he
        · cases he
        · rename_i ne
          exact Nat.lt_of_le_of_ne (Nat.le_of_not_lt h) (Ne.symm ne)
    · intro gt
      rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt gt)),
        ite_eq_right (Nat.ne_of_gt gt)]

private theorem rank_bytes (xs : Bytes) :
    rank xs = readNat xs.length xs + 256 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    rw [rank, List.length_cons, readNat, ih, Nat.mul_add, Nat.pow_succ,
      Nat.mul_comm (256 ^ bs.length) 256, Nat.add_assoc]

theorem numbers {a b : Bytes} (ha : a.length = 8) (hb : b.length = 8) :
    compareWords a b =
      (if readNat 8 a < readNat 8 b then .less
      else if readNat 8 a = readNat 8 b then .equal else .greater) := by
  unfold compareWords
  rw [rank_bytes a, rank_bytes b, ha, hb]
  simp only [Nat.add_lt_add_iff_right, Nat.add_left_inj]

private theorem input {cm : CallerMemory} {v : Val} {bs : Bytes}
    (h : Reads cm v bs) (len : bs.length = 8) : wordInput cm v = some bs := by
  cases h with
  | slice p n xs read size =>
    rw [List.length_map, size] at len
    dsimp only [wordInput, wordSource]
    rw [ite_eq_left len]
    unfold byteCmpRead at read
    rw [len, ite_eq_right (by decide : Nat.beq 8 0 ≠ true)] at read
    cases id : p.allocId with
    | none => rw [id] at read; cases read
    | some aid =>
      rw [id] at read
      dsimp only at read ⊢
      cases h : readBytes (entryMemoryWithCaller cm)
          ⟨aid, p.offsetBytes.toNat⟩ 8 0 with
      | error e => rw [h] at read; cases read
      | ok bytes =>
        rw [h] at read
        dsimp only at read
        split at read
        · cases read
        · cases ho : initBytes? bytes with
          | none => rw [ho] at read; cases read
          | some data =>
            rw [ho] at read
            cases read
            dsimp only
            rw [ho]
            rfl

theorem law {p : Program} {cmp read : DefId} {cname rname : String}
    (c : Specifies p cmp cname compareWord)
    (r : Specifies p read rname fromWord) : WordLaw p cmp read := by
  refine ⟨total, ?_, ?_, ?_⟩
  · intro a b ha hb
    rw [numbers ha hb]
    split
    · exact ⟨fun _ => by assumption, fun _ => rfl⟩
    · rename_i h
      refine ⟨?_, fun lt => False.elim (h lt)⟩
      split <;> intro he <;> cases he
  · intro body q v bs found valid args data size
    let ⟨_, hb, _, result⟩ := r
    rw [found] at hb
    cases hb
    let ⟨_, eq, done⟩ := result q valid
    simp only [fromWord, args] at eq
    rw [input data size] at eq
    cases eq
    exact done
  · intro body q v w a b found valid args x y ha hb
    let ⟨_, hc, _, result⟩ := c
    rw [found] at hc
    cases hc
    let ⟨_, eq, done⟩ := result q valid
    simp only [compareWord, args] at eq
    rw [input x ha, input y hb] at eq
    cases eq
    exact done

-- The first differing byte alone would select the wrong child.
theorem little_endian :
    compareWords [255,0,0,0,0,0,0,0] [0,1,0,0,0,0,0,0] = .less ∧
    compareBytes [255,0,0,0,0,0,0,0] [0,1,0,0,0,0,0,0] = .greater :=
  ⟨(numbers rfl rfl).trans rfl, rfl⟩

end WordOrder
