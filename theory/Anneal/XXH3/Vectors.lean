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
public import Anneal.LeBytes

@[expose] public section

namespace Anneal.XXH3.Vectors

/-!
# Kernel checks against the seeded xxHash sanity vectors

The pinned [upstream test](https://github.com/Cyan4973/xxHash/blob/35b0373c697b5f160d3db26b1cbb45a0d5ba788c/cli/xsum_sanity_check.c)
defines XSUM_fillTestBuffer and the XSUM_XXH3 and XSUM_XXH128 tables. Its
generator constants differ from the algorithm's mixing constants. The
128-bit literals put the second word of each expected pair first.
-/

def prime32 : Nat := 2654435761
def prime64 : Nat := 11400714785074694797

/-- Byte i is the top byte after i wrapping multiplications by prime64.
Split the exponent at 64-byte boundaries for kernel reduction. -/
def sampleByte (i : Nat) : Nat :=
  let stride := low (Nat.pow prime64 64)
  let a := Nat.pow stride (Nat.div i 64)
  let b := Nat.pow prime64 (Nat.mod i 64)
  Nat.shiftRight (low (prime32 * a * b)) 56

def sampleBlock (i : Nat) : Nat :=
  let half := fun offset => rounds 32 0 fun j acc =>
    Nat.add acc (Nat.shiftLeft (sampleByte (64 * i + offset + j)) (8 * j))
  half 0 + Nat.shiftLeft (half 32) 256

def packed (n : Nat) : Nat :=
  rounds (Nat.div (n + 63) 64) 0 fun i acc =>
    Nat.add acc (Nat.shiftLeft (sampleBlock i) (512 * i))

/-- Take the first n bytes of the generated blocks. -/
def sample (n : Nat) : List UInt8 :=
  (LeBytes.toLeBytesAux n (packed n)).map UInt8.ofBitVec

/-- Compress the reduction of the input list to two rewrites. This keeps
even the 2367-byte vectors within the default elaborator depth limit. -/
theorem sampleLength (n : Nat) : (sample n).length = n := by
  have h : ∀ xs : List (BitVec 8),
      (xs.map UInt8.ofBitVec).length = xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change (xs.map UInt8.ofBitVec).length + 1 = xs.length + 1
      rw [ih]
  exact (h _).trans (LeBytes.toLeBytesAux_length n (packed n))

theorem sampleValue (n : Nat) :
    littleEndian (sample n) = Nat.mod (packed n) (Nat.shiftLeft 1 (n * 8)) := by
  have h : ∀ xs : List (BitVec 8),
      littleEndian (xs.map UInt8.ofBitVec) = LeBytes.fromLeBytes xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change x.toNat + 256 * littleEndian (xs.map UInt8.ofBitVec) =
        x.toNat + 256 * LeBytes.fromLeBytes xs
      rw [ih]
  have hp : ∀ x k, Nat.shiftLeft x k = x * Nat.pow 2 k := by
    intro x k
    induction k generalizing x with
    | zero => exact (Nat.mul_one x).symm
    | succ k ih =>
      change Nat.shiftLeft (2 * x) k = x * Nat.pow 2 (k + 1)
      have hs : Nat.pow 2 (k + 1) = Nat.pow 2 k * 2 := Nat.pow_succ 2 k
      rw [ih, hs, Nat.mul_comm 2 x, Nat.mul_assoc,
        Nat.mul_comm 2 (Nat.pow 2 k)]
  rw [hp, Nat.one_mul]
  exact (h _).trans (LeBytes.fromLeBytes_toLeBytesAux n (packed n))

def data (n : Nat) : Nat := Nat.mod (packed n) (Nat.shiftLeft 1 (n * 8))

def matches64 (n seed result : Nat) : Prop :=
  XXH3_64bits_withSeed (sample n) (BitVec.ofNat 64 seed) =
    BitVec.ofNat 64 result

theorem check64 {n seed result : Nat}
    (h : digest64 n (data n) (low seed) = result) :
    matches64 n seed result := by
  unfold matches64 XXH3_64bits_withSeed
  rw [sampleLength, sampleValue]
  exact congrArg (BitVec.ofNat 64) h

def matches128 (n seed result : Nat) : Prop :=
  XXH3_128bits_withSeed (sample n) (BitVec.ofNat 64 seed) =
    BitVec.ofNat 128 result

theorem check128 {n seed result : Nat}
    (h : digest128 n (data n) (low seed) = result) :
    matches128 n seed result := by
  unfold matches128 XXH3_128bits_withSeed
  rw [sampleLength, sampleValue]
  exact congrArg (BitVec.ofNat 128) h

/-! ## XXH3-64 with and without a seed -/

theorem vector64_0_0 :
    matches64 0 0 0x2D06800538D394C2 := check64 rfl

theorem vector64_0_prime64 :
    matches64 0 prime64 0xA8A6B918B2F0364A := check64 rfl

theorem vector64_1_0 :
    matches64 1 0 0xC44BDFF4074EECDB := check64 rfl

theorem vector64_1_prime64 :
    matches64 1 prime64 0x032BE332DD766EF8 := check64 rfl

theorem vector64_6_0 :
    matches64 6 0 0x27B56A84CD2D7325 := check64 rfl

theorem vector64_6_prime64 :
    matches64 6 prime64 0x84589C116AB59AB9 := check64 rfl

theorem vector64_12_0 :
    matches64 12 0 0xA713DAF0DFBB77E7 := check64 rfl

theorem vector64_12_prime64 :
    matches64 12 prime64 0xE7303E1B2336DE0E := check64 rfl

theorem vector64_24_0 :
    matches64 24 0 0xA3FE70BF9D3510EB := check64 rfl

theorem vector64_24_prime64 :
    matches64 24 prime64 0x850E80FC35BDD690 := check64 rfl

theorem vector64_48_0 :
    matches64 48 0 0x397DA259ECBA1F11 := check64 rfl

theorem vector64_48_prime64 :
    matches64 48 prime64 0xADC2CBAA44ACC616 := check64 rfl

theorem vector64_80_0 :
    matches64 80 0 0xBCDEFBBB2C47C90A := check64 rfl

theorem vector64_80_prime64 :
    matches64 80 prime64 0xC6DD0CB699532E73 := check64 rfl

theorem vector64_195_0 :
    matches64 195 0 0xCD94217EE362EC3A := check64 rfl

theorem vector64_195_prime64 :
    matches64 195 prime64 0xBA68003D370CB3D9 := check64 rfl

theorem vector64_403_0 :
    matches64 403 0 0xCDEB804D65C6DEA4 := check64 rfl

theorem vector64_403_prime64 :
    matches64 403 prime64 0x6259F6ECFD6443FD := check64 rfl

theorem vector64_512_0 :
    matches64 512 0 0x617E49599013CB6B := check64 rfl

theorem vector64_512_prime64 :
    matches64 512 prime64 0x3CE457DE14C27708 := check64 rfl

theorem vector64_2048_0 :
    matches64 2048 0 0xDD59E2C3A5F038E0 := check64 rfl

theorem vector64_2048_prime64 :
    matches64 2048 prime64 0x66F81670669ABABC := check64 rfl

theorem vector64_2099_0 :
    matches64 2099 0 0xC6B9D9B3FC9AC765 := check64 rfl

theorem vector64_2099_prime64 :
    matches64 2099 prime64 0x184F316843663974 := check64 rfl

theorem vector64_2240_0 :
    matches64 2240 0 0x6E73A90539CF2948 := check64 rfl

theorem vector64_2240_prime64 :
    matches64 2240 prime64 0x757BA8487D1B5247 := check64 rfl

theorem vector64_2367_0 :
    matches64 2367 0 0xCB37AEB9E5D361ED := check64 rfl

theorem vector64_2367_prime64 :
    matches64 2367 prime64 0xD2DB3415B942B42A := check64 rfl

/-! ## XXH3-128 with and without a seed -/

theorem vector128_0_0 :
    matches128 0 0 0x99AA06D3014798D86001C324468D497F := check128 rfl

theorem vector128_0_prime32 :
    matches128 0 prime32 0x92220AE55E14AB505444F7869C671AB0 := check128 rfl

theorem vector128_1_0 :
    matches128 1 0 0xA6CD5E9392000F6AC44BDFF4074EECDB := check128 rfl

theorem vector128_1_prime32 :
    matches128 1 prime32 0x89B99554BA22467CB53D5557E7F76F8D := check128 rfl

theorem vector128_6_0 :
    matches128 6 0 0x082AFE0B8162D12A3E7039BDDA43CFC6 := check128 rfl

theorem vector128_6_prime32 :
    matches128 6 prime32 0x5A865B5389ABD2B1269D8F70BE98856E := check128 rfl

theorem vector128_12_0 :
    matches128 12 0 0x6E3EFD8FC7802B18061A192713F69AD9 := check128 rfl

theorem vector128_12_prime32 :
    matches128 12 prime32 0xD7E09D518A3405D39BE9F9A67F3C7DFB := check128 rfl

theorem vector128_24_0 :
    matches128 24 0 0x0CE966E4678D37611E7044D28B1B901D := check128 rfl

theorem vector128_24_prime32 :
    matches128 24 prime32 0x3162026714A6A243D7304C54EBAD40A9 := check128 rfl

theorem vector128_48_0 :
    matches128 48 0 0xA002AC4E5478227EF942219AED80F67B := check128 rfl

theorem vector128_48_prime32 :
    matches128 48 prime32 0x163ADDE36C0722957BA3C3E453A1934E := check128 rfl

theorem vector128_81_0 :
    matches128 81 0 0x4952F58181AB00425E8BAFB9F95FB803 := check128 rfl

theorem vector128_81_prime32 :
    matches128 81 prime32 0x2724EC7ADC750FB6703FBB3D7A5F755C := check128 rfl

theorem vector128_222_0 :
    matches128 222 0 0x337E09641B948717F1AEBD597CEC6B3A := check128 rfl

theorem vector128_222_prime32 :
    matches128 222 prime32 0x91820016621E97F1AE995BB8AF917A8D := check128 rfl

theorem vector128_403_0 :
    matches128 403 0 0x1B6DE21E332DD73DCDEB804D65C6DEA4 := check128 rfl

theorem vector128_403_prime64 :
    matches128 403 prime64 0xBED311971E0BE8F26259F6ECFD6443FD := check128 rfl

theorem vector128_512_0 :
    matches128 512 0 0x18D2D110DCC9BCA1617E49599013CB6B := check128 rfl

theorem vector128_512_prime64 :
    matches128 512 prime64 0x925D06B8EC5B80403CE457DE14C27708 := check128 rfl

theorem vector128_2048_0 :
    matches128 2048 0 0xF736557FD47073A5DD59E2C3A5F038E0 := check128 rfl

theorem vector128_2048_prime32 :
    matches128 2048 prime32 0x7FB03F7E7186C3EA230D43F30206260B := check128 rfl

theorem vector128_2240_0 :
    matches128 2240 0 0xCCB134FBFA7CE49D6E73A90539CF2948 := check128 rfl

theorem vector128_2240_prime32 :
    matches128 2240 prime32 0x50A1FE17B338995FED385111126FBA6F := check128 rfl

theorem vector128_2367_0 :
    matches128 2367 0 0xE89C0F6FF369B427CB37AEB9E5D361ED := check128 rfl

theorem vector128_2367_prime32 :
    matches128 2367 prime32 0xD23AAE4B76C31ECB6F5360AE69C2F406 := check128 rfl

end Anneal.XXH3.Vectors
end
