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
public import Init.Data.BitVec.BasicAux
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.Core.BitVecMirBridge
public import Anneal.NatBitwise
public import Anneal.InitLemmas
public import Anneal.Simd.X86

/-!
# Exact results of the x86 register kernels

The 4-lane and 8-lane theorems evaluate the same `execCoreCallOp`
sequences as `Anneal.Simd.X86`. All lanes are arbitrary bit patterns.
These equalities concern register values. They leave the memory and
control flow of the enclosing MIR functions to their callers.

Treat each 128-bit shuffle block separately. Mask 78 exchanges two
adjacent lanes. Mask 49 puts each lane's high dword where the next
unsigned multiply reads its low dword.
-/

public section
namespace Anneal.Simd.X86

open Trusted.MirAst Trusted.MirSemantics Anneal.Core
open Anneal.NatBitwise Anneal.InitLemmas

/-- Accumulate one stripe lane, using the neighboring *data* word. -/
@[expose] def step (a x neighbor key : BitVec 64) : BitVec 64 :=
  let z := Nat.xor x.toNat key.toNat
  (a + neighbor) + BitVec.ofNat 64 (Nat.mod z (Nat.pow 2 32) * Nat.shiftRight z 32)

/-- Scramble with a logical shift and two unsigned 32-bit multiplies.
The high product contributes only its low 32 bits after the left shift. -/
@[expose] def scrambleWord (a key : BitVec 64) : BitVec 64 :=
  let z := Nat.xor (Nat.xor a.toNat (Nat.shiftRight a.toNat 47)) key.toNat
  BitVec.ofNat 64 (Nat.mod z (Nat.pow 2 32) * 0x9E3779B1) +
    BitVec.ofNat 64 (Nat.shiftLeft (Nat.shiftRight z 32 * 0x9E3779B1) 32)

/-! ## Extraction and recombination of packed fields -/

/-- Joining two non-overlapping fields by OR preserves the low field. -/
private theorem low_join {x : Nat} (y w : Nat) (hx : x < Nat.pow 2 w) :
    Nat.mod (Nat.lor x (Nat.shiftLeft y w)) (Nat.pow 2 w) = x := by
  apply eq_of_testBit_eq
  intro i
  rw [testBit_mod_two_pow, testBit_lor, testBit_shiftLeft]
  cases Nat.lt_or_ge i w with
  | inl hi =>
    rw [decide_eq_true hi, decide_eq_false (Nat.not_le_of_gt hi)]
    cases x.testBit i <;> rfl
  | inr hi =>
    rw [decide_eq_false (Nat.not_lt_of_ge hi),
      testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hx (nat_two_pow_le_of_le hi))]
    rfl

private theorem high_join {x : Nat} (y w : Nat) (hx : x < Nat.pow 2 w) :
    Nat.shiftRight (Nat.lor x (Nat.shiftLeft y w)) w = y := by
  apply eq_of_testBit_eq
  intro i
  have hi := Nat.le_add_left w i
  rw [testBit_shiftRight, testBit_lor, testBit_shiftLeft,
    testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hx (nat_two_pow_le_of_le hi)),
    decide_eq_true hi, Nat.add_sub_cancel]
  rfl

private theorem join_halves (x w : Nat) :
    Nat.lor (Nat.mod x (Nat.pow 2 w)) (Nat.shiftLeft (Nat.shiftRight x w) w) = x := by
  apply eq_of_testBit_eq
  intro i
  rw [testBit_lor, testBit_mod_two_pow, testBit_shiftLeft, testBit_shiftRight]
  cases Nat.lt_or_ge i w with
  | inl hi =>
    rw [decide_eq_true hi, decide_eq_false (Nat.not_le_of_gt hi)]
    cases x.testBit i <;> rfl
  | inr hi =>
    rw [decide_eq_false (Nat.not_lt_of_ge hi), decide_eq_true hi, Nat.sub_add_cancel hi]
    rfl

private theorem high_dword (x : Nat) :
    Nat.mod (Nat.shiftRight x 32) (Nat.pow 2 32) =
      Nat.shiftRight (Nat.mod x (Nat.pow 2 64)) 32 := by
  apply eq_of_testBit_eq
  intro i
  rw [testBit_mod_two_pow, testBit_shiftRight, testBit_shiftRight, testBit_mod_two_pow]
  cases Nat.lt_or_ge i 32 with
  | inl hi =>
    have h : i + 32 < 64 := Nat.add_lt_add_right hi 32
    rw [decide_eq_true hi, decide_eq_true h]
  | inr hi =>
    have h : 64 ≤ i + 32 := Nat.add_le_add_right hi 32
    rw [decide_eq_false (Nat.not_lt_of_ge hi), decide_eq_false (Nat.not_lt_of_ge h)]

private theorem shift96 (x : Nat) :
    Nat.shiftRight x 96 = Nat.shiftRight (Nat.shiftRight x 64) 32 := by
  apply eq_of_testBit_eq
  intro i
  rw [testBit_shiftRight, testBit_shiftRight, testBit_shiftRight, Nat.add_assoc]

private theorem low_mod (x : Nat) :
    Nat.mod (Nat.mod x (Nat.pow 2 64)) (Nat.pow 2 32) =
      Nat.mod x (Nat.pow 2 32) :=
  nat_mod_mod_of_dvd rfl

private theorem high_lt (x : BitVec 64) :
    Nat.shiftRight x.toNat 32 < Nat.pow 2 32 := by
  have h := high_dword x.toNat
  rw [nat_mod_eq_of_lt x.isLt] at h
  rw [← h]
  exact nat_mod_lt _ (nat_two_pow_pos _)

private theorem product_lt {a b : Nat}
    (ha : a < Nat.pow 2 32) (hb : b < Nat.pow 2 32) : a * b < Nat.pow 2 64 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_of_lt ha))
    (Nat.mul_lt_mul_of_pos_left hb (nat_two_pow_pos 32))

private theorem ofNat_eq (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  apply Anneal.BitVec.eq_of_toNat_eq
  rw [Anneal.BitVec.toNat_ofNat]
  exact nat_mod_eq_of_lt x.isLt

/-! ## Shuffle masks for one 128-bit pair -/

private def block (x y : BitVec 64) : Nat := Nat.lor x.toNat (Nat.shiftLeft y.toNat 64)

private def dword (x : Nat) (offset : Nat) : Nat :=
  Nat.land (Nat.shiftRight x offset) 4294967295

private theorem dword_eq (x i : Nat) :
    dword x i = Nat.mod (Nat.shiftRight x i) (Nat.pow 2 32) :=
  land_two_pow_sub_one_eq_mod _ 32

private theorem d0 (x y : BitVec 64) :
    dword (block x y) 0 = Nat.mod x.toNat (Nat.pow 2 32) := by
  rw [dword_eq]
  change Nat.mod (block x y) (Nat.pow 2 32) = _
  rw [← low_mod]
  unfold block
  rw [low_join _ 64 x.isLt]

private theorem d1 (x y : BitVec 64) :
    dword (block x y) 32 = Nat.shiftRight x.toNat 32 := by
  rw [dword_eq, high_dword]
  unfold block
  rw [low_join _ 64 x.isLt]

private theorem d2 (x y : BitVec 64) :
    dword (block x y) 64 = Nat.mod y.toNat (Nat.pow 2 32) := by
  rw [dword_eq]
  unfold block
  rw [high_join _ 64 x.isLt]

private theorem d3 (x y : BitVec 64) :
    dword (block x y) 96 = Nat.shiftRight y.toNat 32 := by
  rw [dword_eq, shift96]
  unfold block
  rw [high_join _ 64 x.isLt, high_dword, nat_mod_eq_of_lt y.isLt]

/-- With immediate 49 the dwords in a 128-bit block come from positions
1, 0, 3, 0. Each output lane therefore has its original high dword in
the low half. Both upper halves get the first input's low dword. -/
private def highFirst (x first : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (Nat.lor (Nat.shiftRight x.toNat 32)
    (Nat.shiftLeft (Nat.mod first.toNat (Nat.pow 2 32)) 32))

private theorem highFirst_low (x y : BitVec 64) :
    Nat.mod (highFirst x y).toNat (Nat.pow 2 32) = Nat.shiftRight x.toNat 32 := by
  unfold highFirst
  rw [Anneal.BitVec.toNat_ofNat, low_mod, low_join _ 32 (high_lt x)]

private theorem shuffle49 (x y : BitVec 64) {xs ys : List Val}
    (h : x86Shuffle 49 xs = .ok ys) :
    x86Shuffle 49 (lane x :: lane y :: xs) =
      .ok (lane (highFirst x x) :: lane (highFirst y x) :: ys) := by
  change x86Shuffle 49 (.scalar (bvToScalar .i64 true x) ::
    .scalar (bvToScalar .i64 true y) :: xs) = _
  rw [x86Shuffle, h]
  dsimp only
  rw [laneBits x, laneBits y]
  change Except.ok (ε := FaultKind)
    (x86Lane (Nat.lor (dword (block x y) 32) (Nat.shiftLeft (dword (block x y) 0) 32)) ::
     x86Lane (Nat.lor (dword (block x y) 96) (Nat.shiftLeft (dword (block x y) 0) 32)) ::
     ys) = _
  rw [d0, d1, d3]
  rfl

/-- Immediate 78 selects positions 2, 3, 0, 1, swapping the two lanes. -/
private theorem shuffle78 (x y : BitVec 64) {xs ys : List Val}
    (h : x86Shuffle 78 xs = .ok ys) :
    x86Shuffle 78 (lane x :: lane y :: xs) = .ok (lane y :: lane x :: ys) := by
  change x86Shuffle 78 (.scalar (bvToScalar .i64 true x) ::
    .scalar (bvToScalar .i64 true y) :: xs) = _
  rw [x86Shuffle, h]
  dsimp only
  rw [laneBits x, laneBits y]
  change Except.ok (ε := FaultKind)
    (x86Lane (Nat.lor (dword (block x y) 64) (Nat.shiftLeft (dword (block x y) 96) 32)) ::
     x86Lane (Nat.lor (dword (block x y) 0) (Nat.shiftLeft (dword (block x y) 32) 32)) ::
     ys) = _
  rw [d0, d1, d2, d3, join_halves, join_halves]
  change Except.ok (ε := FaultKind)
    (lane (BitVec.ofNat 64 y.toNat) :: lane (BitVec.ofNat 64 x.toNat) :: ys) = _
  rw [ofNat_eq, ofNat_eq]

private theorem shuffle49_4 (x0 x1 x2 x3 : BitVec 64) :
    unary false .shuffle 49 (pack [x0, x1, x2, x3]) =
      .ok (pack [highFirst x0 x0, highFirst x1 x0, highFirst x2 x2, highFirst x3 x2]) :=
  unaryPacked false .shuffle 49 _ _ rfl rfl
    (shuffle49 x0 x1 (shuffle49 x2 x3 (xs := []) (ys := []) rfl))

private theorem shuffle78_4 (x0 x1 x2 x3 : BitVec 64) :
    unary false .shuffle 78 (pack [x0, x1, x2, x3]) =
      .ok (pack [x1, x0, x3, x2]) :=
  unaryPacked false .shuffle 78 _ _ rfl rfl
    (shuffle78 x0 x1 (shuffle78 x2 x3 (xs := []) (ys := []) rfl))

private theorem shuffle49_8 (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 64) :
    unary true .shuffle 49 (pack [x0, x1, x2, x3, x4, x5, x6, x7]) =
      .ok (pack [highFirst x0 x0, highFirst x1 x0, highFirst x2 x2, highFirst x3 x2,
                 highFirst x4 x4, highFirst x5 x4, highFirst x6 x6, highFirst x7 x6]) :=
  unaryPacked true .shuffle 49 _ _ rfl rfl
    (shuffle49 x0 x1 (shuffle49 x2 x3
      (shuffle49 x4 x5 (shuffle49 x6 x7 (xs := []) (ys := []) rfl))))

private theorem shuffle78_8 (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 64) :
    unary true .shuffle 78 (pack [x0, x1, x2, x3, x4, x5, x6, x7]) =
      .ok (pack [x1, x0, x3, x2, x5, x4, x7, x6]) :=
  unaryPacked true .shuffle 78 _ _ rfl rfl
    (shuffle78 x0 x1 (shuffle78 x2 x3
      (shuffle78 x4 x5 (shuffle78 x6 x7 (xs := []) (ys := []) rfl))))

/-! ## Logical shifts -/

private theorem shiftRight47 (b : Bool) (xs : List (BitVec 64)) (hx : xs.length = width b) :
    unary b .right 47 (pack xs) = .ok (pack (xs.map (shifted false 47))) :=
  unaryPacked b .right 47 xs _ hx rfl (shiftExact false 47 xs)

private theorem shiftLeft32 (b : Bool) (xs : List (BitVec 64)) (hx : xs.length = width b) :
    unary b .left 32 (pack xs) = .ok (pack (xs.map (shifted true 32))) :=
  unaryPacked b .left 32 xs _ hx rfl (shiftExact true 32 xs)

/-! ## Scalar forms of the two products -/

private theorem step_eq (a x neighbor key first : BitVec 64) :
    (a + neighbor) + mulLow (Anneal.BitVec.xor x key)
      (highFirst (Anneal.BitVec.xor x key) first) = step a x neighbor key := by
  unfold mulLow
  rw [highFirst_low]
  rfl

private def mixed (a key : BitVec 64) : BitVec 64 :=
  Anneal.BitVec.xor (Anneal.BitVec.xor a (shifted false 47 a)) key

private theorem fold_mixed (a key : BitVec 64) :
    Anneal.BitVec.xor (Anneal.BitVec.xor a (shifted false 47 a)) key = mixed a key := rfl

private theorem mixed_bits (a key : BitVec 64) :
    (mixed a key).toNat =
      Nat.xor (Nat.xor a.toNat (Nat.shiftRight a.toNat 47)) key.toNat := by
  change Nat.xor (Nat.xor a.toNat (BitVec.ofNat 64 (Nat.shiftRight a.toNat 47)).toNat)
    key.toNat = _
  have h : Nat.shiftRight a.toNat 47 < Nat.pow 2 64 :=
    Nat.lt_of_le_of_lt (Nat.shiftRight_le a.toNat 47) a.isLt
  rw [Anneal.BitVec.toNat_ofNat, nat_mod_eq_of_lt h]

private theorem joined_product (z first p : BitVec 64) :
    mulLow z p + shifted true 32 (mulLow (highFirst z first) p) =
    BitVec.ofNat 64 (Nat.mod z.toNat (Nat.pow 2 32) * Nat.mod p.toNat (Nat.pow 2 32)) +
      BitVec.ofNat 64 (Nat.shiftLeft
        (Nat.shiftRight z.toNat 32 * Nat.mod p.toNat (Nat.pow 2 32)) 32) := by
  have h := product_lt (high_lt z) (nat_mod_lt p.toNat (nat_two_pow_pos 32))
  change mulLow z p + BitVec.ofNat 64
    (Nat.shiftLeft (mulLow (highFirst z first) p).toNat 32) = _
  unfold mulLow
  rw [highFirst_low, Anneal.BitVec.toNat_ofNat, nat_mod_eq_of_lt h]

private theorem scrambleWord_eq (a key first : BitVec 64) :
    mulLow (mixed a key) (BitVec.ofNat 64 0x9E3779B19E3779B1) +
      shifted true 32 (mulLow (highFirst (mixed a key) first)
        (BitVec.ofNat 64 0x9E3779B19E3779B1)) = scrambleWord a key := by
  rw [joined_product, mixed_bits]
  rfl

private theorem bindPacked {r : Except FaultKind Val} {xs : List (BitVec 64)}
    {f : Val → Except FaultKind Val} {v : Val} (h : r = .ok (pack xs))
    (k : f (pack xs) = .ok v) :
    Except.bind r f = .ok v := by
  rw [h]
  exact k

/-! ## Kernels on arbitrary packed inputs -/

theorem generate4 (neg seed x0 x1 x2 x3 : BitVec 64) :
    generate false neg seed (pack [x0, x1, x2, x3]) =
      .ok (pack [x0 + seed, x1 + neg, x2 + seed, x3 + neg]) := by
  unfold generate
  refine bindPacked (seedPacked false neg seed) ?_
  exact addPacked false _ _ rfl rfl

theorem generate8 (neg seed x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 64) :
    generate true neg seed (pack [x0, x1, x2, x3, x4, x5, x6, x7]) =
      .ok (pack [x0 + seed, x1 + neg, x2 + seed, x3 + neg,
                 x4 + seed, x5 + neg, x6 + seed, x7 + neg]) := by
  unfold generate
  refine bindPacked (seedPacked true neg seed) ?_
  exact addPacked true _ _ rfl rfl

theorem accumulate4 (a0 a1 a2 a3 x0 x1 x2 x3 k0 k1 k2 k3 : BitVec 64) :
    accumulate false (pack [a0, a1, a2, a3]) (pack [x0, x1, x2, x3])
      (pack [k0, k1, k2, k3]) =
      .ok (pack [step a0 x0 x1 k0, step a1 x1 x0 k1,
                 step a2 x2 x3 k2, step a3 x3 x2 k3]) := by
  unfold accumulate
  refine bindPacked (xorPacked false _ _ rfl rfl) ?_
  dsimp only [List.zipWith]
  refine bindPacked (shuffle49_4 _ _ _ _) ?_
  refine bindPacked (mulPacked false _ _ rfl rfl) ?_
  refine bindPacked (shuffle78_4 x0 x1 x2 x3) ?_
  refine bindPacked (addPacked false _ _ rfl rfl) ?_
  rw [addPacked]
  · dsimp only [List.zipWith]
    simp only [step_eq]
  · rfl
  · rfl

theorem accumulate8 (a0 a1 a2 a3 a4 a5 a6 a7
    x0 x1 x2 x3 x4 x5 x6 x7
    k0 k1 k2 k3 k4 k5 k6 k7 : BitVec 64) :
    accumulate true (pack [a0, a1, a2, a3, a4, a5, a6, a7])
      (pack [x0, x1, x2, x3, x4, x5, x6, x7]) (pack [k0, k1, k2, k3, k4, k5, k6, k7]) =
      .ok (pack [step a0 x0 x1 k0, step a1 x1 x0 k1,
                 step a2 x2 x3 k2, step a3 x3 x2 k3,
                 step a4 x4 x5 k4, step a5 x5 x4 k5,
                 step a6 x6 x7 k6, step a7 x7 x6 k7]) := by
  unfold accumulate
  refine bindPacked (xorPacked true _ _ rfl rfl) ?_
  dsimp only [List.zipWith]
  refine bindPacked (shuffle49_8 _ _ _ _ _ _ _ _) ?_
  refine bindPacked (mulPacked true _ _ rfl rfl) ?_
  refine bindPacked (shuffle78_8 x0 x1 x2 x3 x4 x5 x6 x7) ?_
  refine bindPacked (addPacked true _ _ rfl rfl) ?_
  rw [addPacked]
  · dsimp only [List.zipWith]
    simp only [step_eq]
  · rfl
  · rfl

theorem scramble4 (a0 a1 a2 a3 k0 k1 k2 k3 : BitVec 64) :
    scramble false (pack [a0, a1, a2, a3]) (pack [k0, k1, k2, k3]) =
      .ok (pack [scrambleWord a0 k0, scrambleWord a1 k1,
                 scrambleWord a2 k2, scrambleWord a3 k3]) := by
  unfold scramble
  refine bindPacked (primePacked false) ?_
  refine bindPacked (shiftRight47 false _ rfl) ?_
  refine bindPacked (xorPacked false _ _ rfl rfl) ?_
  refine bindPacked (xorPacked false _ _ rfl rfl) ?_
  dsimp only [List.zipWith, List.map]
  refine bindPacked (shuffle49_4 _ _ _ _) ?_
  refine bindPacked (mulPacked false _ _ rfl rfl) ?_
  refine bindPacked (mulPacked false _ _ rfl rfl) ?_
  refine bindPacked (shiftLeft32 false _ rfl) ?_
  rw [addPacked]
  · have hw : width false = 4 := rfl
    rw [hw]
    dsimp only [List.zipWith, List.map, List.replicate]
    simp only [fold_mixed, scrambleWord_eq]
  · rfl
  · rfl

theorem scramble8 (a0 a1 a2 a3 a4 a5 a6 a7 k0 k1 k2 k3 k4 k5 k6 k7 : BitVec 64) :
    scramble true (pack [a0, a1, a2, a3, a4, a5, a6, a7])
      (pack [k0, k1, k2, k3, k4, k5, k6, k7]) =
      .ok (pack [scrambleWord a0 k0, scrambleWord a1 k1,
                 scrambleWord a2 k2, scrambleWord a3 k3,
                 scrambleWord a4 k4, scrambleWord a5 k5,
                 scrambleWord a6 k6, scrambleWord a7 k7]) := by
  unfold scramble
  refine bindPacked (primePacked true) ?_
  refine bindPacked (shiftRight47 true _ rfl) ?_
  refine bindPacked (xorPacked true _ _ rfl rfl) ?_
  refine bindPacked (xorPacked true _ _ rfl rfl) ?_
  dsimp only [List.zipWith, List.map]
  refine bindPacked (shuffle49_8 _ _ _ _ _ _ _ _) ?_
  refine bindPacked (mulPacked true _ _ rfl rfl) ?_
  refine bindPacked (mulPacked true _ _ rfl rfl) ?_
  refine bindPacked (shiftLeft32 true _ rfl) ?_
  rw [addPacked]
  · have hw : width true = 8 := rfl
    rw [hw]
    dsimp only [List.zipWith, List.map, List.replicate]
    simp only [fold_mixed, scrambleWord_eq]
  · rfl
  · rfl

end Anneal.Simd.X86

end
