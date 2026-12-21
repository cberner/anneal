-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module

prelude
public import Anneal.Xxh3.Spec

public section

/-!
# XXH3 Test Vectors (`Anneal.Xxh3.Vectors`)

The seeded XXH3-64 and XXH3-128 sanity vectors of xxHash's `xxhsum`
(`cli/xsum_sanity_check.c`, `XSUM_XXH3_testdata` and
`XSUM_XXH128_testdata`, release v0.8.2), each checked by computation with
`decide`. Together they reach every size class of `xxh3_64` and `xxh3_128`:
empty, 1-3, 4-8, 9-16, 17-128 and 129-240 bytes, and large inputs that end
inside a block, on a stripe boundary, on a block boundary, and after a
partial block, with seed 0 (the default secret) and with a nonzero seed (a
derived secret).

The input of length `n` is the first `n` bytes of `xxhsum`'s pseudorandom
sanity buffer (`sanityBuffer`). Each vector is stated on `xxh3_64` or
`xxh3_128` of that list; `xxh3_64_sanityBuffer` and `xxh3_128_sanityBuffer`
rewrite it to the same hash of `sanityInput`, which computes each byte
directly, before `decide` evaluates it.
-/

namespace Anneal.Xxh3.Vectors

open Anneal.FixedWidth

/-- `acc * b ^ e % m` by repeated squaring, for `e < 2 ^ k`. It stops once
`e` reaches 0, so small exponents take few steps. -/
@[expose] def powMod (m : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | k + 1, b, e, acc =>
    if e = 0 then acc
    else powMod m k (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc)

/-- Byte `i` of `xxhsum`'s sanity buffer (`XSUM_fillTestBuffer`): the top
byte of `byteGen`, which starts at `PRIME32` and is multiplied by `PRIME64`
modulo `2^64` after each byte. -/
@[expose] def sanityByte (i : Nat) : U8 :=
  BitVec.ofNat 8 (2654435761 *
    powMod (2 ^ 64) 64 11400714785074694797 i 1 % 2 ^ 64 / 2 ^ 56)

/-- The first `n` bytes of the sanity buffer, by offset: `byteAt` of
`sanityBuffer n`. -/
@[expose] def sanityInput (n i : Nat) : U8 :=
  if i < n then sanityByte i else 0

/-- `k` sanity bytes from offset `i`. -/
@[expose] def sanityFrom : Nat → Nat → Bytes
  | 0, _ => []
  | k + 1, i => sanityByte i :: sanityFrom k (i + 1)

/-- The first `n` bytes of the sanity buffer. -/
@[expose] def sanityBuffer (n : Nat) : Bytes := sanityFrom n 0

theorem length_sanityFrom : ∀ k i, (sanityFrom k i).length = k
  | 0, _ => rfl
  | k + 1, i => by
    rw [sanityFrom, List.length_cons, length_sanityFrom k (i + 1)]

theorem byteAt_sanityFrom : ∀ k i j,
    byteAt (sanityFrom k i) j = if j < k then sanityByte (i + j) else 0
  | 0, _, _ => rfl
  | k + 1, i, 0 => by
    simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_zero]; rfl
  | k + 1, i, j + 1 => by
    show byteAt (sanityFrom k (i + 1)) j = _
    rw [byteAt_sanityFrom k (i + 1) j, Nat.add_assoc, Nat.add_comm 1 j]
    simp only [Nat.succ_lt_succ_iff]

theorem byteAt_sanityBuffer (n : Nat) :
    byteAt (sanityBuffer n) = sanityInput n := by
  funext j
  rw [sanityBuffer, byteAt_sanityFrom, Nat.zero_add]
  rfl

theorem xxh3_64_sanityBuffer (n : Nat) (seed : U64) :
    xxh3_64 (sanityBuffer n) seed = xxh3_64Of n (sanityInput n) seed := by
  rw [xxh3_64, byteAt_sanityBuffer, sanityBuffer, length_sanityFrom]

theorem xxh3_128_sanityBuffer (n : Nat) (seed : U64) :
    xxh3_128 (sanityBuffer n) seed = xxh3_128Of n (sanityInput n) seed := by
  rw [xxh3_128, byteAt_sanityBuffer, sanityBuffer, length_sanityFrom]

/-- The sanity tests' `PRIME32` seed. -/
@[expose] def PRIME32 : U64 := 2654435761

/-- The sanity tests' `PRIME64` seed. -/
@[expose] def PRIME64 : U64 := 11400714785074694797

/-! ## XXH3-64 -/

theorem xxh3_64_0_0 :
    xxh3_64 (sanityBuffer 0) 0 = 0x2D06800538D394C2 := by
  rw [xxh3_64_sanityBuffer]; decide

theorem xxh3_64_0_p64 :
    xxh3_64 (sanityBuffer 0) PRIME64 = 0xA8A6B918B2F0364A := by
  rw [xxh3_64_sanityBuffer]; decide

theorem xxh3_64_1_0 :
    xxh3_64 (sanityBuffer 1) 0 = 0xC44BDFF4074EECDB := by
  rw [xxh3_64_sanityBuffer]; decide

theorem xxh3_64_1_p64 :
    xxh3_64 (sanityBuffer 1) PRIME64 = 0x032BE332DD766EF8 := by
  rw [xxh3_64_sanityBuffer]; decide

theorem xxh3_64_6_0 :
    xxh3_64 (sanityBuffer 6) 0 = 0x27B56A84CD2D7325 := by
  rw [xxh3_64_sanityBuffer]; decide

theorem xxh3_64_6_p64 :
    xxh3_64 (sanityBuffer 6) PRIME64 = 0x84589C116AB59AB9 := by
  rw [xxh3_64_sanityBuffer]; decide

theorem xxh3_64_12_0 :
    xxh3_64 (sanityBuffer 12) 0 = 0xA713DAF0DFBB77E7 := by
  rw [xxh3_64_sanityBuffer]; decide

theorem xxh3_64_12_p64 :
    xxh3_64 (sanityBuffer 12) PRIME64 = 0xE7303E1B2336DE0E := by
  rw [xxh3_64_sanityBuffer]; decide

theorem xxh3_64_24_0 :
    xxh3_64 (sanityBuffer 24) 0 = 0xA3FE70BF9D3510EB := by
  rw [xxh3_64_sanityBuffer]; decide

theorem xxh3_64_24_p64 :
    xxh3_64 (sanityBuffer 24) PRIME64 = 0x850E80FC35BDD690 := by
  rw [xxh3_64_sanityBuffer]; decide

theorem xxh3_64_48_0 :
    xxh3_64 (sanityBuffer 48) 0 = 0x397DA259ECBA1F11 := by
  rw [xxh3_64_sanityBuffer]; decide

theorem xxh3_64_48_p64 :
    xxh3_64 (sanityBuffer 48) PRIME64 = 0xADC2CBAA44ACC616 := by
  rw [xxh3_64_sanityBuffer]; decide

theorem xxh3_64_80_0 :
    xxh3_64 (sanityBuffer 80) 0 = 0xBCDEFBBB2C47C90A := by
  rw [xxh3_64_sanityBuffer]; decide

theorem xxh3_64_80_p64 :
    xxh3_64 (sanityBuffer 80) PRIME64 = 0xC6DD0CB699532E73 := by
  rw [xxh3_64_sanityBuffer]; decide

theorem xxh3_64_195_0 :
    xxh3_64 (sanityBuffer 195) 0 = 0xCD94217EE362EC3A := by
  rw [xxh3_64_sanityBuffer]; decide

theorem xxh3_64_195_p64 :
    xxh3_64 (sanityBuffer 195) PRIME64 = 0xBA68003D370CB3D9 := by
  rw [xxh3_64_sanityBuffer]; decide

theorem xxh3_64_403_0 :
    xxh3_64 (sanityBuffer 403) 0 = 0xCDEB804D65C6DEA4 := by
  rw [xxh3_64_sanityBuffer]; decide

theorem xxh3_64_403_p64 :
    xxh3_64 (sanityBuffer 403) PRIME64 = 0x6259F6ECFD6443FD := by
  rw [xxh3_64_sanityBuffer]; decide

theorem xxh3_64_512_0 :
    xxh3_64 (sanityBuffer 512) 0 = 0x617E49599013CB6B := by
  rw [xxh3_64_sanityBuffer]; decide

theorem xxh3_64_512_p64 :
    xxh3_64 (sanityBuffer 512) PRIME64 = 0x3CE457DE14C27708 := by
  rw [xxh3_64_sanityBuffer]; decide

theorem xxh3_64_2048_0 :
    xxh3_64 (sanityBuffer 2048) 0 = 0xDD59E2C3A5F038E0 := by
  rw [xxh3_64_sanityBuffer]; decide

theorem xxh3_64_2048_p64 :
    xxh3_64 (sanityBuffer 2048) PRIME64 = 0x66F81670669ABABC := by
  rw [xxh3_64_sanityBuffer]; decide

theorem xxh3_64_2099_0 :
    xxh3_64 (sanityBuffer 2099) 0 = 0xC6B9D9B3FC9AC765 := by
  rw [xxh3_64_sanityBuffer]; decide

theorem xxh3_64_2099_p64 :
    xxh3_64 (sanityBuffer 2099) PRIME64 = 0x184F316843663974 := by
  rw [xxh3_64_sanityBuffer]; decide

theorem xxh3_64_2240_0 :
    xxh3_64 (sanityBuffer 2240) 0 = 0x6E73A90539CF2948 := by
  rw [xxh3_64_sanityBuffer]; decide

theorem xxh3_64_2240_p64 :
    xxh3_64 (sanityBuffer 2240) PRIME64 = 0x757BA8487D1B5247 := by
  rw [xxh3_64_sanityBuffer]; decide

theorem xxh3_64_2367_0 :
    xxh3_64 (sanityBuffer 2367) 0 = 0xCB37AEB9E5D361ED := by
  rw [xxh3_64_sanityBuffer]; decide

theorem xxh3_64_2367_p64 :
    xxh3_64 (sanityBuffer 2367) PRIME64 = 0xD2DB3415B942B42A := by
  rw [xxh3_64_sanityBuffer]; decide

/-! ## XXH3-128 -/

theorem xxh3_128_0_0 :
    xxh3_128 (sanityBuffer 0) 0 =
      mk128 0x6001C324468D497F 0x99AA06D3014798D8 := by
  rw [xxh3_128_sanityBuffer]; decide

theorem xxh3_128_0_p32 :
    xxh3_128 (sanityBuffer 0) PRIME32 =
      mk128 0x5444F7869C671AB0 0x92220AE55E14AB50 := by
  rw [xxh3_128_sanityBuffer]; decide

theorem xxh3_128_1_0 :
    xxh3_128 (sanityBuffer 1) 0 =
      mk128 0xC44BDFF4074EECDB 0xA6CD5E9392000F6A := by
  rw [xxh3_128_sanityBuffer]; decide

theorem xxh3_128_1_p32 :
    xxh3_128 (sanityBuffer 1) PRIME32 =
      mk128 0xB53D5557E7F76F8D 0x89B99554BA22467C := by
  rw [xxh3_128_sanityBuffer]; decide

theorem xxh3_128_6_0 :
    xxh3_128 (sanityBuffer 6) 0 =
      mk128 0x3E7039BDDA43CFC6 0x082AFE0B8162D12A := by
  rw [xxh3_128_sanityBuffer]; decide

theorem xxh3_128_6_p32 :
    xxh3_128 (sanityBuffer 6) PRIME32 =
      mk128 0x269D8F70BE98856E 0x5A865B5389ABD2B1 := by
  rw [xxh3_128_sanityBuffer]; decide

theorem xxh3_128_12_0 :
    xxh3_128 (sanityBuffer 12) 0 =
      mk128 0x061A192713F69AD9 0x6E3EFD8FC7802B18 := by
  rw [xxh3_128_sanityBuffer]; decide

theorem xxh3_128_12_p32 :
    xxh3_128 (sanityBuffer 12) PRIME32 =
      mk128 0x9BE9F9A67F3C7DFB 0xD7E09D518A3405D3 := by
  rw [xxh3_128_sanityBuffer]; decide

theorem xxh3_128_24_0 :
    xxh3_128 (sanityBuffer 24) 0 =
      mk128 0x1E7044D28B1B901D 0x0CE966E4678D3761 := by
  rw [xxh3_128_sanityBuffer]; decide

theorem xxh3_128_24_p32 :
    xxh3_128 (sanityBuffer 24) PRIME32 =
      mk128 0xD7304C54EBAD40A9 0x3162026714A6A243 := by
  rw [xxh3_128_sanityBuffer]; decide

theorem xxh3_128_48_0 :
    xxh3_128 (sanityBuffer 48) 0 =
      mk128 0xF942219AED80F67B 0xA002AC4E5478227E := by
  rw [xxh3_128_sanityBuffer]; decide

theorem xxh3_128_48_p32 :
    xxh3_128 (sanityBuffer 48) PRIME32 =
      mk128 0x7BA3C3E453A1934E 0x163ADDE36C072295 := by
  rw [xxh3_128_sanityBuffer]; decide

theorem xxh3_128_81_0 :
    xxh3_128 (sanityBuffer 81) 0 =
      mk128 0x5E8BAFB9F95FB803 0x4952F58181AB0042 := by
  rw [xxh3_128_sanityBuffer]; decide

theorem xxh3_128_81_p32 :
    xxh3_128 (sanityBuffer 81) PRIME32 =
      mk128 0x703FBB3D7A5F755C 0x2724EC7ADC750FB6 := by
  rw [xxh3_128_sanityBuffer]; decide

theorem xxh3_128_222_0 :
    xxh3_128 (sanityBuffer 222) 0 =
      mk128 0xF1AEBD597CEC6B3A 0x337E09641B948717 := by
  rw [xxh3_128_sanityBuffer]; decide

theorem xxh3_128_222_p32 :
    xxh3_128 (sanityBuffer 222) PRIME32 =
      mk128 0xAE995BB8AF917A8D 0x91820016621E97F1 := by
  rw [xxh3_128_sanityBuffer]; decide

theorem xxh3_128_403_0 :
    xxh3_128 (sanityBuffer 403) 0 =
      mk128 0xCDEB804D65C6DEA4 0x1B6DE21E332DD73D := by
  rw [xxh3_128_sanityBuffer]; decide

theorem xxh3_128_403_p64 :
    xxh3_128 (sanityBuffer 403) PRIME64 =
      mk128 0x6259F6ECFD6443FD 0xBED311971E0BE8F2 := by
  rw [xxh3_128_sanityBuffer]; decide

theorem xxh3_128_512_0 :
    xxh3_128 (sanityBuffer 512) 0 =
      mk128 0x617E49599013CB6B 0x18D2D110DCC9BCA1 := by
  rw [xxh3_128_sanityBuffer]; decide

theorem xxh3_128_512_p64 :
    xxh3_128 (sanityBuffer 512) PRIME64 =
      mk128 0x3CE457DE14C27708 0x925D06B8EC5B8040 := by
  rw [xxh3_128_sanityBuffer]; decide

theorem xxh3_128_2048_0 :
    xxh3_128 (sanityBuffer 2048) 0 =
      mk128 0xDD59E2C3A5F038E0 0xF736557FD47073A5 := by
  rw [xxh3_128_sanityBuffer]; decide

theorem xxh3_128_2048_p32 :
    xxh3_128 (sanityBuffer 2048) PRIME32 =
      mk128 0x230D43F30206260B 0x7FB03F7E7186C3EA := by
  rw [xxh3_128_sanityBuffer]; decide

theorem xxh3_128_2240_0 :
    xxh3_128 (sanityBuffer 2240) 0 =
      mk128 0x6E73A90539CF2948 0xCCB134FBFA7CE49D := by
  rw [xxh3_128_sanityBuffer]; decide

theorem xxh3_128_2240_p32 :
    xxh3_128 (sanityBuffer 2240) PRIME32 =
      mk128 0xED385111126FBA6F 0x50A1FE17B338995F := by
  rw [xxh3_128_sanityBuffer]; decide

theorem xxh3_128_2367_0 :
    xxh3_128 (sanityBuffer 2367) 0 =
      mk128 0xCB37AEB9E5D361ED 0xE89C0F6FF369B427 := by
  rw [xxh3_128_sanityBuffer]; decide

theorem xxh3_128_2367_p32 :
    xxh3_128 (sanityBuffer 2367) PRIME32 =
      mk128 0x6F5360AE69C2F406 0xD23AAE4B76C31ECB := by
  rw [xxh3_128_sanityBuffer]; decide

end Anneal.Xxh3.Vectors

end
