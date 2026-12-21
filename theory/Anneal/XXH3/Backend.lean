-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.XXH3
public import Anneal.BitVecArith
public import Anneal.InitLemmas

@[expose] public section
namespace Anneal.XXH3

/-!
# Refining the scalar lanes with vector kernels

A backend consumes the eight words of a stripe at once. The order within
each pair matters. An input word contributes its product to its own lane
and its unchanged bits to the neighboring lane. The input accumulator
is immutable throughout the step. Failure of a register operation is
observable as `none`.

This models the arithmetic after little-endian reads. Memory safety, the
iterator control flow and feature availability in a captured program
require separate proofs.
-/

/-- Both NEON and x86 split the multiplicand at bit 32. -/
theorem splitMul (z p : Nat) :
    BitVec.ofNat 64 (Nat.shiftLeft (Nat.shiftRight z 32 * p) 32 +
      Nat.mod z (Nat.pow 2 32) * p) = BitVec.ofNat 64 (z * p) := by
  have right : Nat.shiftRight z 32 = Nat.div z (Nat.pow 2 32) :=
    Nat.shiftRight_eq_div_pow z 32
  have left (n : Nat) : Nat.shiftLeft n 32 = n * Nat.pow 2 32 :=
    Nat.shiftLeft_eq n 32
  rw [left, right, Nat.mul_comm _ (Nat.pow 2 32), ← Nat.mul_assoc,
    ← Nat.add_mul]
  exact congrArg (fun n => BitVec.ofNat 64 (n * p))
    (Nat.div_add_mod z (Nat.pow 2 32))

def step (a x neighbor key : BitVec 64) : BitVec 64 :=
  let z := Nat.xor x.toNat key.toNat
  BitVec.ofNat 64 (a.toNat + (neighbor.toNat + low32 z * Nat.shiftRight z 32))

def scrambleWord (a k : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (Nat.xor (xorShift a.toNat 47) k.toNat * p32_1)

theorem ofNat_add (x y : Nat) :
    BitVec.ofNat 64 x + BitVec.ofNat 64 y = BitVec.ofNat 64 (x + y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, InitLemmas.nat_mod_add_mod, InitLemmas.nat_add_mod_mod]

theorem addProduct (a x : BitVec 64) (p : Nat) :
    a + x + BitVec.ofNat 64 p = BitVec.ofNat 64 (a.toNat + (x.toNat + p)) := by
  have left : a + x = BitVec.ofNat 64 (a.toNat + x.toNat) := rfl
  rw [left, ofNat_add, Nat.add_assoc]

def laneProduct (x k : BitVec 64) : Nat :=
  let z := Nat.xor x.toNat k.toNat
  low32 z * Nat.shiftRight z 32

/-- Two consecutive iterations of `accumulate_stripe_generic`, starting
at an even index. The second update to each word sees the first update. -/
def scalarPair (a b x y k l : BitVec 64) : BitVec 64 × BitVec 64 :=
  let b' := b + x
  let a' := a + BitVec.ofNat 64 (laneProduct x k)
  (a' + y, b' + BitVec.ofNat 64 (laneProduct y l))

private theorem productFirst (a y : BitVec 64) (p : Nat) :
    a + BitVec.ofNat 64 p + y = BitVec.ofNat 64 (a.toNat + (y.toNat + p)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    InitLemmas.nat_add_mod_mod, InitLemmas.nat_mod_add_mod,
    Nat.add_assoc, Nat.add_comm p]

theorem scalarPair_eq (a b x y k l : BitVec 64) :
    scalarPair a b x y k l = (step a x y k, step b y x l) := by
  unfold scalarPair
  dsimp only
  rw [productFirst, addProduct]
  rfl

/-- Eight consecutive little-endian words, in increasing address order. -/
structure Stripe where
  w0 : BitVec 64
  w1 : BitVec 64
  w2 : BitVec 64
  w3 : BitVec 64
  w4 : BitVec 64
  w5 : BitVec 64
  w6 : BitVec 64
  w7 : BitVec 64

def Stripe.ofFn (f : Nat → BitVec 64) : Stripe :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7⟩

def Stripe.get (s : Stripe) (i : Nat) : BitVec 64 :=
  match i with
  | 0 => s.w0
  | 1 => s.w1
  | 2 => s.w2
  | 3 => s.w3
  | 4 => s.w4
  | 5 => s.w5
  | 6 => s.w6
  | _ => s.w7

def accumulateStripe (a x k : Stripe) : Stripe :=
  Stripe.ofFn fun i => step (a.get i) (x.get i) (x.get (Nat.xor i 1)) (k.get i)

def scrambleStripe (a k : Stripe) : Stripe :=
  Stripe.ofFn fun i => scrambleWord (a.get i) (k.get i)

structure Backend where
  accum : Stripe → Stripe → Stripe → Option Stripe
  scramble : Stripe → Stripe → Option Stripe
  generate : BitVec 64 → Option Nat

structure Backend.Correct (b : Backend) : Prop where
  accum : ∀ a x k, b.accum a x k = some (accumulateStripe a x k)
  scramble : ∀ a k, b.scramble a k = some (scrambleStripe a k)
  generate : ∀ seed, b.generate seed = some (deriveSecret seed.toNat)

end Anneal.XXH3
end
