-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.XXH3.Large
public import Anneal.LeBytes

@[expose] public section

namespace Anneal.XXH3.Neon

/-!
# Little-endian AArch64 NEON stripe arithmetic

The [Rust kernels](https://github.com/cberner/xxh3/blob/9a1ebc79489fdd846c5bf73cee808c26bb9219ed/src/xxh3.rs#L419-L582)
`accumulate_stripe_neon` and `scramble_accumulators_neon` process four
pairs of words. Among their arithmetic and shuffle operations, only
`vextq_u64` moves data between words. We model it on pairs and the other
operations on each word, including the eight bytewise XORs.

The intrinsic definitions are in `arm_shared/neon/generated.rs` under
`library/stdarch/crates/core_arch/src` in `rust-lang/rust` at
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`. This proof starts with
register values. `Anneal.Simd.Neon` proves that the modeled intrinsics compute
these functions. The connection to a captured body, memory safety and CPU
feature checks are separate obligations.
-/

abbrev Pair := BitVec 64 × BitVec 64

/-- On little-endian targets, `vextq_u64` with offset one selects the
last word of the first vector and the first word of the second. -/
def extract1 (x y : Pair) : Pair := (x.2, y.1)

/-- One word of `vreinterpretq_u64_u8(veorq_u8(x, k))`. -/
def xorBytes (x k : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (LeBytes.fromLeBytes
    (List.zipWith BitVec.xor (LeBytes.toLeBytes 8 x) (LeBytes.toLeBytes 8 k)))

/-- `vmovn_u64` keeps the low half. `vshrn_n_u64` shifts before narrowing. -/
def narrow (x : BitVec 64) : BitVec 32 := BitVec.ofNat 32 x.toNat

def shiftNarrow (x : BitVec 64) : BitVec 32 := narrow (BitVec.ushr x 32)

/-- `vmull_u32` widens both factors before multiplication. -/
def mulLong (x y : BitVec 32) : BitVec 64 :=
  BitVec.ofNat 64 (x.toNat * y.toNat)

/-- `vmlal_u32` adds the wide product with 64-bit wraparound. -/
def mulAddLong (a : BitVec 64) (x y : BitVec 32) : BitVec 64 :=
  a + mulLong x y

/-- `vaddq_u64` wraps before `vmlal_u32` adds the product. -/
def step (a x neighbor key : BitVec 64) : BitVec 64 :=
  let result := a + neighbor
  let z := xorBytes x key
  mulAddLong result (narrow z) (shiftNarrow z)

def accumulatePair (a x k : Pair) : Pair :=
  let y := extract1 x x
  (step a.1 x.1 y.1 k.1, step a.2 x.2 y.2 k.2)

/-- The checked conversion of `PRIME32[0]` to `u32` succeeds. -/
def prime : BitVec 32 := BitVec.ofNatLT 0x9E3779B1 (by decide)

/-- `vshrq_n_u64` and two `veorq_u64` operations form the keyed word.
Each lane receives the same prime from `vdup_n_u32`. The `vshlq_n_u64`
shift discards overflow before the low product is added. -/
def scrambleWord (a k : BitVec 64) : BitVec 64 :=
  let shifted := BitVec.ushr a 47
  let z := BitVec.xor (BitVec.xor a shifted) k
  let top := BitVec.shl (mulLong (shiftNarrow z) prime) 32
  mulAddLong top (narrow z) prime

def scramblePair (a k : Pair) : Pair :=
  (scrambleWord a.1 k.1, scrambleWord a.2 k.2)

-- Splitting off a byte commutes with XOR for both the remainder and
-- the quotient. Iterate this fact for the byte lanes of a whole word.
private theorem xorByte (a b : Nat) :
    BitVec.xor (BitVec.ofNat 8 a) (BitVec.ofNat 8 b) =
      BitVec.ofNat 8 (Nat.xor a b) := by
  apply BitVec.eq_of_toNat_eq
  apply NatBitwise.eq_of_testBit_eq
  intro i
  simp only [BitVec.toNat_xor, BitVec.toNat_ofNat,
    NatBitwise.testBit_xor, NatBitwise.testBit_mod_two_pow]
  cases decide (i < 8) <;> rfl

private theorem xorRest (a b : Nat) :
    Nat.xor (Nat.div a 256) (Nat.div b 256) = Nat.div (Nat.xor a b) 256 := by
  have drop (n : Nat) : Nat.div n 256 = Nat.shiftRight n 8 :=
    Eq.symm (Nat.shiftRight_eq_div_pow n 8)
  simp only [drop]
  apply NatBitwise.eq_of_testBit_eq
  intro i
  simp only [NatBitwise.testBit_xor, NatBitwise.testBit_shiftRight]

private theorem xorList (n a b : Nat) :
    List.zipWith BitVec.xor (LeBytes.toLeBytesAux n a)
      (LeBytes.toLeBytesAux n b) = LeBytes.toLeBytesAux n (Nat.xor a b) := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    simp only [LeBytes.toLeBytesAux_succ, List.zipWith_cons_cons, xorByte, ih]
    exact congrArg (fun v => BitVec.ofNat 8 (Nat.xor a b) ::
      LeBytes.toLeBytesAux n v) (xorRest a b)

theorem xorBytes_eq (x k : BitVec 64) : xorBytes x k = BitVec.xor x k := by
  unfold xorBytes LeBytes.toLeBytes
  rw [xorList]
  change BitVec.ofNat 64 (LeBytes.fromLeBytes
    (LeBytes.toLeBytes 8 (BitVec.xor x k))) = _
  rw [LeBytes.fromLeBytes_toLeBytes]
  apply BitVec.eq_of_toNat_eq
  exact Nat.mod_eq_of_lt (BitVec.xor x k).isLt

private theorem shiftNarrow_exact (x : BitVec 64) :
    (shiftNarrow x).toNat = Nat.shiftRight x.toNat 32 := by
  apply Nat.mod_eq_of_lt
  have shift : Nat.shiftRight x.toNat 32 = Nat.div x.toNat (Nat.pow 2 32) :=
    Nat.shiftRight_eq_div_pow x.toNat 32
  rw [BitVec.toNat_ushr, shift]
  exact InitLemmas.nat_div_lt_of_lt_mul x.isLt

private theorem mulLong_exact (x y : BitVec 32) :
    (mulLong x y).toNat = x.toNat * y.toNat := by
  apply Nat.mod_eq_of_lt
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right y.toNat (Nat.le_of_lt x.isLt))
    (Nat.mul_lt_mul_of_pos_left y.isLt (Nat.two_pow_pos 32))

-- Both kernels wrap the addend before the multiply-add. We can defer
-- that reduction to the final sum, even if the addend overflowed.
private theorem mulAddLong_eq (a : Nat) (x y : BitVec 32) :
    mulAddLong (BitVec.ofNat 64 a) x y =
      BitVec.ofNat 64 (a + x.toNat * y.toNat) := by
  apply BitVec.eq_of_toNat_eq
  unfold mulAddLong
  rw [BitVec.toNat_add, mulLong_exact, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    InitLemmas.nat_mod_add_mod]

theorem step_eq (a x neighbor key : BitVec 64) :
    step a x neighbor key = XXH3.step a x neighbor key := by
  have sum : a + neighbor = BitVec.ofNat 64 (a.toNat + neighbor.toNat) := rfl
  unfold step
  dsimp only
  rw [sum, xorBytes_eq, mulAddLong_eq, shiftNarrow_exact, Nat.add_assoc]
  rfl

theorem scrambleWord_eq (a k : BitVec 64) :
    scrambleWord a k = XXH3.scrambleWord a k := by
  unfold scrambleWord BitVec.shl
  dsimp only
  rw [mulAddLong_eq, mulLong_exact, shiftNarrow_exact]
  unfold narrow
  rw [BitVec.toNat_ofNat, splitMul, show prime.toNat = p32_1 from rfl]
  rfl

theorem accumulatePair_eq (a x k : Pair) :
    accumulatePair a x k =
      (XXH3.step a.1 x.1 x.2 k.1, XXH3.step a.2 x.2 x.1 k.2) := by
  simp only [accumulatePair, extract1, step_eq]

theorem scramblePair_eq (a k : Pair) :
    scramblePair a k =
      (XXH3.scrambleWord a.1 k.1, XXH3.scrambleWord a.2 k.2) := by
  simp only [scramblePair, scrambleWord_eq]

def fromPairs (a b c d : Pair) : Stripe :=
  ⟨a.1, a.2, b.1, b.2, c.1, c.2, d.1, d.2⟩

def accumulateStripe (a x k : Stripe) : Stripe :=
  fromPairs
    (accumulatePair (a.w0, a.w1) (x.w0, x.w1) (k.w0, k.w1))
    (accumulatePair (a.w2, a.w3) (x.w2, x.w3) (k.w2, k.w3))
    (accumulatePair (a.w4, a.w5) (x.w4, x.w5) (k.w4, k.w5))
    (accumulatePair (a.w6, a.w7) (x.w6, x.w7) (k.w6, k.w7))

def scrambleStripe (a k : Stripe) : Stripe :=
  fromPairs
    (scramblePair (a.w0, a.w1) (k.w0, k.w1))
    (scramblePair (a.w2, a.w3) (k.w2, k.w3))
    (scramblePair (a.w4, a.w5) (k.w4, k.w5))
    (scramblePair (a.w6, a.w7) (k.w6, k.w7))

theorem accumulateStripe_eq (a x k : Stripe) :
    accumulateStripe a x k = XXH3.accumulateStripe a x k := by
  simp only [accumulateStripe, accumulatePair_eq]
  rfl

theorem scrambleStripe_eq (a k : Stripe) :
    scrambleStripe a k = XXH3.scrambleStripe a k := by
  simp only [scrambleStripe, scramblePair_eq]
  rfl

/-- Both large NEON paths use the scalar secret generator. -/
def backend : Backend where
  accum a x k := some (accumulateStripe a x k)
  scramble a k := some (scrambleStripe a k)
  generate seed := some (deriveSecret seed.toNat)

theorem correct : backend.Correct :=
  ⟨fun a x k => congrArg some (accumulateStripe_eq a x k),
   fun a k => congrArg some (scrambleStripe_eq a k),
   fun _ => rfl⟩

theorem large_eq_scalar (n data : Nat) (seed : BitVec 64) (long : 240 < n) :
    backend.large n data seed = scalar.large n data seed :=
  correct.eq_scalar n data seed long

/-- The shared stripe loop succeeds and gives both specified digests. -/
theorem large_eq_spec (input : List UInt8) (seed : BitVec 64)
    (long : 240 < input.length) :
    backend.large input.length (littleEndian input) seed =
      some (XXH3_64bits_withSeed input seed,
            XXH3_128bits_withSeed input seed) :=
  correct.large input.length (littleEndian input) seed long

end Anneal.XXH3.Neon
end
