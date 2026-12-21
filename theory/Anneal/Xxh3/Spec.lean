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
public import Init.Data.BitVec.BasicAux
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Bitwise.Basic
public import Init.Data.List.Basic
public import Anneal.FixedWidth

public section

/-!
# XXH3 Reference Specification (`Anneal.Xxh3.Spec`)

A Lean model of XXH3-64 and XXH3-128 with a seed (`XXH3_64bits_withSeed`,
`XXH3_128bits_withSeed`), written from the xxHash specification
(`doc/xxhash_spec.md`, version 0.2.0, by Yann Collet and Adrien Wu) and
checked against the official test vectors in `Anneal.Xxh3.Vectors`.

Each definition follows one block of the specification and keeps its names:
`hash64Empty` is "Empty input", `hash64Small13` is "1-3 bytes of input",
`mixStep` and `mixTwoChunks` are the medium-input "Mixing operation",
`accumulate`, `scramble` and `finalMerge` are the large-input steps, and
`deriveSecret` is the seed-derived secret. The top-level `xxh3_64` and
`xxh3_128` dispatch on the input length exactly as the specification's
size classes do: 0, 1-3, 4-8, 9-16, 17-128, 129-240 and more than 240 bytes.

Arithmetic is the `Anneal.FixedWidth` vocabulary on `U64`, so a proof about
captured MIR meets these definitions in the same terms. Every multi-byte read
is little-endian, as the specification requires of both input and secret.

The algorithm reads its input and secret by offset, so the definitions take
them as functions from offset to byte (`Src`). `xxh3_64` and `xxh3_128` take
a `List U8` and read it through `byteAt`; `xxh3_64Of` and `xxh3_128Of` take
the length and the function directly.

`decide` checks the test vectors by evaluating these definitions, and its
recursion limit cannot be raised here. Two devices keep evaluation shallow.
Reads go by offset, so no step walks a long list. Loops pass their
accumulators through `force64` (or `Acc2.force`, `Acc8.force`), which
evaluates each one before the next step, and the large-input loops use
`loop`, which also splits them in halves. `force64_eq` and `loop_eq_iter`
show that these compute the plain iteration.

A 128-bit result is one `U128` with the high half in the upper 64 bits,
which is how `XXH128_hash_t`'s `{low64, high64}` reads as a `u128`.

For inputs longer than 240 bytes the seed always derives the secret. With
seed 0 the derived secret is the default secret, so this agrees with the
reference implementation, which skips the derivation for seed 0.
-/

namespace Anneal.Xxh3

open Anneal.FixedWidth Anneal.LeBytes

/-- A byte string. -/
abbrev Bytes := List U8

/-- Bytes by offset: an input or a secret. -/
abbrev Src := Nat → U8

/-! ## Constants -/

@[expose] def PRIME32_1 : U64 := 0x9E3779B1
@[expose] def PRIME32_2 : U64 := 0x85EBCA77
@[expose] def PRIME32_3 : U64 := 0xC2B2AE3D
@[expose] def PRIME64_1 : U64 := 0x9E3779B185EBCA87
@[expose] def PRIME64_2 : U64 := 0xC2B2AE3D27D4EB4F
@[expose] def PRIME64_3 : U64 := 0x165667B19E3779F9
@[expose] def PRIME64_4 : U64 := 0x85EBCA77C2B2AE63
@[expose] def PRIME64_5 : U64 := 0x27D4EB2F165667C5
@[expose] def PRIME_MX1 : U64 := 0x165667919E3779F9
@[expose] def PRIME_MX2 : U64 := 0x9FB21C651E98DF25

/-- The default 192-byte secret, as 24 rows of 8 bytes. -/
@[expose] def defaultSecretRows : List Bytes := [
  [0xb8, 0xfe, 0x6c, 0x39, 0x23, 0xa4, 0x4b, 0xbe],
  [0x7c, 0x01, 0x81, 0x2c, 0xf7, 0x21, 0xad, 0x1c],
  [0xde, 0xd4, 0x6d, 0xe9, 0x83, 0x90, 0x97, 0xdb],
  [0x72, 0x40, 0xa4, 0xa4, 0xb7, 0xb3, 0x67, 0x1f],
  [0xcb, 0x79, 0xe6, 0x4e, 0xcc, 0xc0, 0xe5, 0x78],
  [0x82, 0x5a, 0xd0, 0x7d, 0xcc, 0xff, 0x72, 0x21],
  [0xb8, 0x08, 0x46, 0x74, 0xf7, 0x43, 0x24, 0x8e],
  [0xe0, 0x35, 0x90, 0xe6, 0x81, 0x3a, 0x26, 0x4c],
  [0x3c, 0x28, 0x52, 0xbb, 0x91, 0xc3, 0x00, 0xcb],
  [0x88, 0xd0, 0x65, 0x8b, 0x1b, 0x53, 0x2e, 0xa3],
  [0x71, 0x64, 0x48, 0x97, 0xa2, 0x0d, 0xf9, 0x4e],
  [0x38, 0x19, 0xef, 0x46, 0xa9, 0xde, 0xac, 0xd8],
  [0xa8, 0xfa, 0x76, 0x3f, 0xe3, 0x9c, 0x34, 0x3f],
  [0xf9, 0xdc, 0xbb, 0xc7, 0xc7, 0x0b, 0x4f, 0x1d],
  [0x8a, 0x51, 0xe0, 0x4b, 0xcd, 0xb4, 0x59, 0x31],
  [0xc8, 0x9f, 0x7e, 0xc9, 0xd9, 0x78, 0x73, 0x64],
  [0xea, 0xc5, 0xac, 0x83, 0x34, 0xd3, 0xeb, 0xc3],
  [0xc5, 0x81, 0xa0, 0xff, 0xfa, 0x13, 0x63, 0xeb],
  [0x17, 0x0d, 0xdd, 0x51, 0xb7, 0xf0, 0xda, 0x49],
  [0xd3, 0x16, 0x55, 0x26, 0x29, 0xd4, 0x68, 0x9e],
  [0x2b, 0x16, 0xbe, 0x58, 0x7d, 0x47, 0xa1, 0xfc],
  [0x8f, 0xf8, 0xb8, 0xd1, 0x7a, 0xd0, 0x31, 0xce],
  [0x45, 0xcb, 0x3a, 0x8f, 0x95, 0x16, 0x04, 0x28],
  [0xaf, 0xd7, 0xfb, 0xca, 0xbb, 0x4b, 0x40, 0x7e]]

/-! ## Reading bytes -/

/-- The byte at offset `i` of a list, or 0 past its end. -/
@[expose] def byteAt : Bytes → Nat → U8
  | [], _ => 0
  | b :: _, 0 => b
  | _ :: bs, i + 1 => byteAt bs i

/-- Row `i` of a table, or `[]` past its end. -/
@[expose] def rowAt : List Bytes → Nat → Bytes
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, i + 1 => rowAt rs i

/-- The default secret by offset. -/
@[expose] def defaultSecret : Src := fun i =>
  byteAt (rowAt defaultSecretRows (i / 8)) (i % 8)

/-- The `k` bytes from offset `off` as a little-endian number. -/
@[expose] def readLE (s : Src) (off : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (s off).toNat + 256 * readLE s (off + 1) k

/-- The little-endian `u32` at offset `off`, zero-extended. -/
@[expose] def read32 (s : Src) (off : Nat) : U64 :=
  BitVec.ofNat 64 (readLE s off 4)

/-- The little-endian `u64` at offset `off`. -/
@[expose] def read64 (s : Src) (off : Nat) : U64 :=
  BitVec.ofNat 64 (readLE s off 8)

/-! ## Helpers -/

/-- `k x`, with `x` evaluated first (`force64_eq`). Loops pass their
accumulators through `force64` so that `decide` evaluates each step before
the next instead of building one deep term, which would exceed its recursion
limit on large inputs. -/
@[expose] def force64 {α : Sort _} (x : U64) (k : U64 → α) : α :=
  match x.toNat with
  | 0 => k 0
  | m + 1 => k (BitVec.ofNat 64 (m + 1))

theorem force64_eq {α : Sort _} (x : U64) (k : U64 → α) :
    force64 x k = k x := by
  unfold force64
  split
  · next h => exact congrArg k (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  · next m h =>
    refine congrArg k (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.toNat_ofNat, h]
    have hlt := x.isLt
    rw [h] at hlt
    exact Nat.mod_eq_of_lt hlt

/-- A length as a `u64`. -/
@[expose] def len64 (n : Nat) : U64 := BitVec.ofNat 64 n

/-- The low 32 bits of `x`, as a `u64`. -/
@[expose] def lo32 (x : U64) : U64 := BitVec.ofNat 64 (x.toNat % 2 ^ 32)

/-- The high 32 bits of `x`, as a `u64`. -/
@[expose] def hi32 (x : U64) : U64 := shr x 32

/-- `bswap32` of the low 32 bits of `x`, as a `u64`. -/
@[expose] def bswap32 (x : U64) : U64 :=
  BitVec.ofNat 64 (fromBeBytes (toLeBytes 4 (BitVec.ofNat 32 x.toNat)))

/-- `x <<< k` on the low 32 bits of `x`, as a `u64`. -/
@[expose] def rotl32 (x : U64) (k : Nat) : U64 :=
  BitVec.ofNat 64 (rotl (BitVec.ofNat 32 x.toNat) k).toNat

/-- `lowerHalf(m) xor higherHalf(m)` of the product `m = x * y`. -/
@[expose] def foldedMul (x y : U64) : U64 :=
  bxor (u128Lo (mulWide x y)) (u128Hi (mulWide x y))

/-- A 128-bit result from its halves. -/
@[expose] def mk128 (lo hi : U64) : U128 :=
  BitVec.ofNat 128 (hi.toNat * 2 ^ 64 + lo.toNat)

/-- `avalanche`, the XXH3 final mix. -/
@[expose] def avalanche (x : U64) : U64 :=
  xorshift (wrappingMul (xorshift x 37) PRIME_MX1) 32

/-- `avalanche_XXH64`, the XXH64 final mix. -/
@[expose] def avalancheXXH64 (x : U64) : U64 :=
  xorshift (wrappingMul (xorshift (wrappingMul (xorshift x 33) PRIME64_2) 29)
    PRIME64_3) 32

/-! ## Loops -/

/-- `f` at `i, ..., i + k - 1` in turn: `f (i + k - 1) (... (f i acc))`. -/
@[expose] def iter {α : Sort _} (f : Nat → α → α) : Nat → Nat → α → α
  | 0, _, acc => acc
  | k + 1, i, acc => iter f k (i + 1) (f i acc)

/-- `iter f k i acc`, splitting the `k` steps in halves at most `d` times. -/
@[expose] def loopGo {α : Sort _} (force : α → (α → α) → α) (f : Nat → α → α) :
    Nat → Nat → Nat → α → α
  | 0, _, _, acc => acc
  | d + 1, k, i, acc =>
    if k = 0 then acc
    else if k = 1 then f i acc
    else force (loopGo force f d (k / 2) i acc)
      (loopGo force f d (k - k / 2) (i + k / 2))

/-- `iter f k i acc` (`loop_eq_iter`), computed as two halves, each evaluated
by `force` before the next, from an evaluated `acc`. `decide` then needs
recursion depth logarithmic, not linear, in `k`. -/
@[expose] def loop {α : Sort _} (force : α → (α → α) → α) (f : Nat → α → α)
    (k i : Nat) (acc : α) : α :=
  force acc (loopGo force f k k i)

theorem iter_add {α : Sort _} (f : Nat → α → α) :
    ∀ a b i acc, iter f (a + b) i acc = iter f b (i + a) (iter f a i acc)
  | 0, b, i, acc => by rw [Nat.zero_add, Nat.add_zero]; rfl
  | a + 1, b, i, acc => by
    rw [Nat.add_right_comm a 1 b]
    show iter f (a + b) (i + 1) (f i acc) =
      iter f b (i + (a + 1)) (iter f a (i + 1) (f i acc))
    rw [iter_add f a b (i + 1) (f i acc), Nat.add_assoc i 1 a, Nat.add_comm 1 a]

theorem loopGo_eq_iter {α : Sort _} (force : α → (α → α) → α)
    (hforce : ∀ a g, force a g = g a) (f : Nat → α → α) :
    ∀ d k i acc, k ≤ d → loopGo force f d k i acc = iter f k i acc
  | 0, k, i, acc, h => by rw [Nat.eq_zero_of_le_zero h]; rfl
  | d + 1, k, i, acc, h => by
    unfold loopGo
    split
    · next hk => rw [hk]; rfl
    · next hk0 =>
      split
      · next hk1 => rw [hk1]; rfl
      · next hk1 =>
        have hpos : 0 < k := Nat.pos_of_ne_zero hk0
        have h2 : 2 ≤ k := Nat.lt_of_le_of_ne hpos (Ne.symm hk1)
        have hhalf : 0 < k / 2 := (Nat.le_div_iff_mul_le Nat.zero_lt_two).2
          (by rw [Nat.one_mul]; exact h2)
        have hlo : k / 2 ≤ d := Nat.le_of_lt_succ
          (Nat.lt_of_lt_of_le (Nat.div_lt_self hpos (Nat.lt_succ_self 1)) h)
        have hhi : k - k / 2 ≤ d := Nat.le_of_lt_succ
          (Nat.lt_of_lt_of_le (Nat.sub_lt hpos hhalf) h)
        rw [hforce, loopGo_eq_iter force hforce f d (k / 2) i acc hlo,
          loopGo_eq_iter force hforce f d (k - k / 2) (i + k / 2) _ hhi,
          ← iter_add, Nat.add_sub_of_le (Nat.div_le_self k 2)]

theorem loop_eq_iter {α : Sort _} (force : α → (α → α) → α)
    (hforce : ∀ a g, force a g = g a) (f : Nat → α → α) (k i : Nat)
    (acc : α) : loop force f k i acc = iter f k i acc := by
  rw [loop, hforce]
  exact loopGo_eq_iter force hforce f k k i acc (Nat.le_refl k)

/-! ## Seed-derived secret -/

/-- The secret size; `withSeed` hashing always uses a 192-byte secret. -/
@[expose] def secretSize : Nat := 192

/-- `deriveSecret(seed)`: the default secret read as 24 little-endian words,
with the seed added to the even-numbered words and subtracted from the
odd-numbered ones. -/
@[expose] def deriveSecret (seed : U64) : Src := fun i =>
  let w := read64 defaultSecret (8 * (i / 8))
  let w' := if i / 8 % 2 = 0 then wrappingAdd w seed else wrappingSub w seed
  BitVec.ofNat 8 ((shr w' (8 * (i % 8))).toNat % 256)

/-! ## Small inputs (0-16 bytes) -/

/-- `XXH3_64_empty`. -/
@[expose] def hash64Empty (secret : Src) (seed : U64) : U64 :=
  avalancheXXH64 (bxor (bxor seed (read64 secret 56)) (read64 secret 64))

/-- `XXH3_128_empty`. -/
@[expose] def hash128Empty (secret : Src) (seed : U64) : U128 :=
  mk128
    (avalancheXXH64 (bxor (bxor seed (read64 secret 64)) (read64 secret 72)))
    (avalancheXXH64 (bxor (bxor seed (read64 secret 80)) (read64 secret 88)))

/-- `combined` for 1-3 bytes: from least to most significant byte, the last
input byte, the length, the first byte and the middle byte. -/
@[expose] def combined13 (n : Nat) (input : Src) : U64 :=
  BitVec.ofNat 64 ((input (n - 1)).toNat + n * 2 ^ 8 +
    (input 0).toNat * 2 ^ 16 + (input (n / 2)).toNat * 2 ^ 24)

/-- `XXH3_64_1to3`. -/
@[expose] def hash64Small13 (n : Nat) (input secret : Src) (seed : U64) :
    U64 :=
  avalancheXXH64 (bxor
    (wrappingAdd (bxor (read32 secret 0) (read32 secret 4)) seed)
    (combined13 n input))

/-- `XXH3_128_1to3`. -/
@[expose] def hash128Small13 (n : Nat) (input secret : Src) (seed : U64) :
    U128 :=
  let c := combined13 n input
  mk128
    (avalancheXXH64 (bxor
      (wrappingAdd (bxor (read32 secret 0) (read32 secret 4)) seed) c))
    (avalancheXXH64 (bxor
      (wrappingSub (bxor (read32 secret 8) (read32 secret 12)) seed)
      (rotl32 (bswap32 c) 13)))

/-- `modifiedSeed` for 4-8 bytes. -/
@[expose] def modifiedSeed (seed : U64) : U64 :=
  bxor seed (shl (bswap32 seed) 32)

/-- `XXH3_64_4to8`. -/
@[expose] def hash64Small48 (n : Nat) (input secret : Src) (seed : U64) :
    U64 :=
  let comb := bor (read32 input (n - 4)) (shl (read32 input 0) 32)
  let v0 := bxor
    (wrappingSub (bxor (read64 secret 8) (read64 secret 16))
      (modifiedSeed seed)) comb
  let v1 := bxor (bxor v0 (rotl v0 49)) (rotl v0 24)
  let v2 := wrappingMul v1 PRIME_MX2
  let v3 := bxor v2 (wrappingAdd (shr v2 35) (len64 n))
  let v4 := wrappingMul v3 PRIME_MX2
  xorshift v4 28

/-- `XXH3_128_4to8`. -/
@[expose] def hash128Small48 (n : Nat) (input secret : Src) (seed : U64) :
    U128 :=
  let comb := bor (read32 input 0) (shl (read32 input (n - 4)) 32)
  let v := bxor
    (wrappingAdd (bxor (read64 secret 16) (read64 secret 24))
      (modifiedSeed seed)) comb
  let m := mulWide v (wrappingAdd PRIME64_1 (shl (len64 n) 2))
  let high := wrappingAdd (u128Hi m) (shl (u128Lo m) 1)
  let low0 := bxor (u128Lo m) (shr high 3)
  let low1 := xorshift low0 35
  let low2 := wrappingMul low1 PRIME_MX2
  mk128 (xorshift low2 28) (avalanche high)

/-- `XXH3_64_9to16`. -/
@[expose] def hash64Small916 (n : Nat) (input secret : Src) (seed : U64) :
    U64 :=
  let low := bxor
    (wrappingAdd (bxor (read64 secret 24) (read64 secret 32)) seed)
    (read64 input 0)
  let high := bxor
    (wrappingSub (bxor (read64 secret 40) (read64 secret 48)) seed)
    (read64 input (n - 8))
  avalanche (wrappingAdd (wrappingAdd (wrappingAdd (len64 n)
    (swapBytes64 low)) high) (foldedMul low high))

/-- `XXH3_128_9to16`. -/
@[expose] def hash128Small916 (n : Nat) (input secret : Src) (seed : U64) :
    U128 :=
  let first := read64 input 0
  let last := read64 input (n - 8)
  let val1 := bxor (bxor
    (wrappingSub (bxor (read64 secret 32) (read64 secret 40)) seed) first) last
  let val2 := bxor
    (wrappingAdd (bxor (read64 secret 48) (read64 secret 56)) seed) last
  let m := mulWide val1 PRIME64_1
  let low0 := wrappingAdd (u128Lo m) (shl (len64 (n - 1)) 54)
  let high0 := wrappingAdd (wrappingAdd (u128Hi m) (shl (hi32 val2) 32))
    (wrappingMul (lo32 val2) PRIME32_2)
  let low1 := bxor low0 (swapBytes64 high0)
  let m2 := mulWide low1 PRIME64_2
  mk128 (avalanche (u128Lo m2))
    (avalanche (wrappingAdd (u128Hi m2) (wrappingMul high0 PRIME64_2)))

/-! ## Medium inputs (17-240 bytes) -/

/-- `mixStep`: the 16 input bytes at `off` against the 16 secret bytes at
`soff`. -/
@[expose] def mixStep (input secret : Src) (off soff : Nat) (seed : U64) :
    U64 :=
  foldedMul
    (bxor (read64 input off) (wrappingAdd (read64 secret soff) seed))
    (bxor (read64 input (off + 8))
      (wrappingSub (read64 secret (soff + 8)) seed))

/-- The two XXH3-128 medium accumulators. -/
structure Acc2 where
  a0 : U64
  a1 : U64

/-- `k acc`, with `acc` evaluated first (see `force64`). -/
@[expose] def Acc2.force {α : Sort _} (acc : Acc2) (k : Acc2 → α) : α :=
  force64 acc.a0 fun a0 => force64 acc.a1 fun a1 => k ⟨a0, a1⟩

theorem Acc2.force_eq {α : Sort _} (acc : Acc2) (k : Acc2 → α) :
    acc.force k = k acc := by
  unfold Acc2.force
  rw [force64_eq, force64_eq]

/-- `mixTwoChunks`: the 16-byte chunks at `off1` and `off2` against the 32
secret bytes at `soff`. -/
@[expose] def mixTwoChunks (input secret : Src) (off1 off2 soff : Nat)
    (seed : U64) (acc : Acc2) : Acc2 :=
  let a0 := wrappingAdd acc.a0 (mixStep input secret off1 soff seed)
  let a1 := wrappingAdd acc.a1 (mixStep input secret off2 (soff + 16) seed)
  ⟨bxor a0 (wrappingAdd (read64 input off2) (read64 input (off2 + 8))),
   bxor a1 (wrappingAdd (read64 input off1) (read64 input (off1 + 8)))⟩

/-- Rounds `i = k-1, ..., 0` of the 17-128 byte loop, XXH3-64. -/
@[expose] def rounds64 (n : Nat) (input secret : Src) (seed : U64) :
    Nat → U64 → U64
  | 0, acc => acc
  | i + 1, acc =>
    force64 (wrappingAdd
        (wrappingAdd acc (mixStep input secret (i * 16) (i * 32) seed))
        (mixStep input secret (n - i * 16 - 16) (i * 32 + 16) seed))
      (rounds64 n input secret seed i)

/-- Rounds `i = k-1, ..., 0` of the 17-128 byte loop, XXH3-128. -/
@[expose] def rounds128 (n : Nat) (input secret : Src) (seed : U64) :
    Nat → Acc2 → Acc2
  | 0, acc => acc
  | i + 1, acc =>
    (mixTwoChunks input secret (i * 16) (n - i * 16 - 16) (i * 32) seed
        acc).force (rounds128 n input secret seed i)

/-- The number of rounds for 17-128 bytes: `((n - 1) >> 5) + 1`. -/
@[expose] def numRounds (n : Nat) : Nat := (n - 1) / 32 + 1

/-- `acc += mixStep(...)` for `k` 16-byte chunks from chunk `i`, XXH3-64.
Chunk `i` is at byte `16 i` and meets the secret at `16 (i - base) + sadd`.
-/
@[expose] def chunks64 (input secret : Src) (seed : U64) (base sadd : Nat) :
    Nat → Nat → U64 → U64
  | 0, _, acc => acc
  | k + 1, i, acc =>
    force64 (wrappingAdd acc
        (mixStep input secret (i * 16) ((i - base) * 16 + sadd) seed))
      (chunks64 input secret seed base sadd k (i + 1))

/-- `mixTwoChunks` for `k` 32-byte chunks from chunk `i`, XXH3-128. Chunk
`i` is at byte `32 i` and meets the secret at `32 (i - base) + sadd`. -/
@[expose] def chunks128 (input secret : Src) (seed : U64) (base sadd : Nat) :
    Nat → Nat → Acc2 → Acc2
  | 0, _, acc => acc
  | k + 1, i, acc =>
    (mixTwoChunks input secret (i * 32) (i * 32 + 16)
        ((i - base) * 32 + sadd) seed acc).force
      (chunks128 input secret seed base sadd k (i + 1))

/-- `XXH3_64_17to240`. -/
@[expose] def hash64Medium (n : Nat) (input secret : Src) (seed : U64) :
    U64 :=
  let acc0 := wrappingMul (len64 n) PRIME64_1
  if n ≤ 128 then
    avalanche (rounds64 n input secret seed (numRounds n) acc0)
  else
    let acc1 := avalanche (chunks64 input secret seed 0 0 8 0 acc0)
    let acc2 := chunks64 input secret seed 8 3 (n / 16 - 8) 8 acc1
    avalanche (wrappingAdd acc2 (mixStep input secret (n - 16) 119 seed))

/-- `XXH3_128_17to240`'s finalization. -/
@[expose] def finish128Medium (n : Nat) (seed : U64) (acc : Acc2) : U128 :=
  mk128 (avalanche (wrappingAdd acc.a0 acc.a1))
    (wrappingSub 0 (avalanche (wrappingAdd (wrappingAdd
      (wrappingMul acc.a0 PRIME64_1) (wrappingMul acc.a1 PRIME64_4))
      (wrappingMul (wrappingSub (len64 n) seed) PRIME64_2))))

/-- `XXH3_128_17to240`. -/
@[expose] def hash128Medium (n : Nat) (input secret : Src) (seed : U64) :
    U128 :=
  let acc0 : Acc2 := ⟨wrappingMul (len64 n) PRIME64_1, 0⟩
  if n ≤ 128 then
    finish128Medium n seed (rounds128 n input secret seed (numRounds n) acc0)
  else
    let acc1 := chunks128 input secret seed 0 0 4 0 acc0
    let acc2 : Acc2 := ⟨avalanche acc1.a0, avalanche acc1.a1⟩
    let acc3 := chunks128 input secret seed 4 3 (n / 32 - 4) 4 acc2
    finish128Medium n seed
      (mixTwoChunks input secret (n - 16) (n - 32) 103 (wrappingSub 0 seed)
        acc3)

/-! ## Large inputs (more than 240 bytes) -/

/-- The eight large-input accumulators. -/
structure Acc8 where
  a0 : U64
  a1 : U64
  a2 : U64
  a3 : U64
  a4 : U64
  a5 : U64
  a6 : U64
  a7 : U64

/-- `k acc`, with `acc` evaluated first (see `force64`). -/
@[expose] def Acc8.force {α : Sort _} (acc : Acc8) (k : Acc8 → α) : α :=
  force64 acc.a0 fun a0 => force64 acc.a1 fun a1 =>
  force64 acc.a2 fun a2 => force64 acc.a3 fun a3 =>
  force64 acc.a4 fun a4 => force64 acc.a5 fun a5 =>
  force64 acc.a6 fun a6 => force64 acc.a7 fun a7 =>
  k ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩

theorem Acc8.force_eq {α : Sort _} (acc : Acc8) (k : Acc8 → α) :
    acc.force k = k acc := by
  unfold Acc8.force
  rw [force64_eq, force64_eq, force64_eq, force64_eq, force64_eq, force64_eq,
    force64_eq, force64_eq]

/-- The initial accumulators. -/
@[expose] def initAcc : Acc8 :=
  ⟨PRIME32_3, PRIME64_1, PRIME64_2, PRIME64_3,
   PRIME64_4, PRIME32_2, PRIME64_5, PRIME32_1⟩

/-- Lane `i`'s contribution to accumulator `i`: the product of the masked
halves of the lane xor its secret word. -/
@[expose] def laneMul (input secret : Src) (off soff i : Nat) : U64 :=
  let v := bxor (read64 input (off + 8 * i)) (read64 secret (soff + 8 * i))
  wrappingMul (lo32 v) (hi32 v)

/-- `accumulate`: the stripe at input offset `off` against the 64 secret
bytes at `soff`. Lane `i` adds itself to accumulator `i xor 1` and its
`laneMul` to accumulator `i`; all updates are additions, so their order does
not matter. -/
@[expose] def accumulate (input secret : Src) (off soff : Nat) (acc : Acc8) :
    Acc8 :=
  let lane := fun i => read64 input (off + 8 * i)
  let mul := laneMul input secret off soff
  ⟨wrappingAdd (wrappingAdd acc.a0 (lane 1)) (mul 0),
   wrappingAdd (wrappingAdd acc.a1 (lane 0)) (mul 1),
   wrappingAdd (wrappingAdd acc.a2 (lane 3)) (mul 2),
   wrappingAdd (wrappingAdd acc.a3 (lane 2)) (mul 3),
   wrappingAdd (wrappingAdd acc.a4 (lane 5)) (mul 4),
   wrappingAdd (wrappingAdd acc.a5 (lane 4)) (mul 5),
   wrappingAdd (wrappingAdd acc.a6 (lane 7)) (mul 6),
   wrappingAdd (wrappingAdd acc.a7 (lane 6)) (mul 7)⟩

/-- One accumulator of `round_scramble`, against secret word `i` of the
last 64 secret bytes. -/
@[expose] def scrambleOne (secret : Src) (a : U64) (i : Nat) : U64 :=
  wrappingMul
    (bxor (xorshift a 47) (read64 secret (secretSize - 64 + 8 * i)))
    PRIME32_1

/-- `round_scramble`. -/
@[expose] def scramble (secret : Src) (acc : Acc8) : Acc8 :=
  ⟨scrambleOne secret acc.a0 0, scrambleOne secret acc.a1 1,
   scrambleOne secret acc.a2 2, scrambleOne secret acc.a3 3,
   scrambleOne secret acc.a4 4, scrambleOne secret acc.a5 5,
   scrambleOne secret acc.a6 6, scrambleOne secret acc.a7 7⟩

/-- Accumulate `k` consecutive stripes from input offset `off`, the `j`-th at
`off + 64 j` against the secret at `8 j`. -/
@[expose] def stripes (input secret : Src) (off k : Nat) (acc : Acc8) : Acc8 :=
  loop Acc8.force (fun j => accumulate input secret (off + 64 * j) (8 * j)) k
    0 acc

/-- The number of stripes in a block, `(secretLength - 64) / 8`. -/
@[expose] def stripesPerBlock : Nat := (secretSize - 64) / 8

/-- The block size in bytes. -/
@[expose] def blockSize : Nat := 64 * stripesPerBlock

/-- `round` over the first `k` blocks: accumulate each block's stripes, then
scramble. -/
@[expose] def blocks (input secret : Src) (k : Nat) (acc : Acc8) : Acc8 :=
  loop Acc8.force
    (fun b acc => scramble secret
      (stripes input secret (b * blockSize) stripesPerBlock acc))
    k 0 acc

/-- Steps 2 and 3 for `n > 240` bytes: every block but the last, then the
last block's full stripes except the final one, then the last 64 bytes. -/
@[expose] def accumulateAll (n : Nat) (input secret : Src) : Acc8 :=
  let nBlocks := (n - 1) / blockSize
  let lastLen := n - nBlocks * blockSize
  let acc1 := blocks input secret nBlocks initAcc
  let acc2 := stripes input secret (nBlocks * blockSize) ((lastLen - 1) / 64)
    acc1
  (accumulate input secret (n - 64) (secretSize - 71) acc2).force id

/-- `finalMerge`. -/
@[expose] def finalMerge (secret : Src) (acc : Acc8) (init : U64)
    (soff : Nat) : U64 :=
  let pair := fun (x y : U64) (i : Nat) =>
    foldedMul (bxor x (read64 secret (soff + 16 * i)))
      (bxor y (read64 secret (soff + 16 * i + 8)))
  avalanche (wrappingAdd (wrappingAdd (wrappingAdd (wrappingAdd init
    (pair acc.a0 acc.a1 0)) (pair acc.a2 acc.a3 1)) (pair acc.a4 acc.a5 2))
    (pair acc.a6 acc.a7 3))

/-- `XXH3_64_large`. -/
@[expose] def hash64Large (n : Nat) (input secret : Src) : U64 :=
  finalMerge secret (accumulateAll n input secret)
    (wrappingMul (len64 n) PRIME64_1) 11

/-- `XXH3_128_large`. -/
@[expose] def hash128Large (n : Nat) (input secret : Src) : U128 :=
  let acc := accumulateAll n input secret
  mk128
    (finalMerge secret acc (wrappingMul (len64 n) PRIME64_1) 11)
    (finalMerge secret acc
      (bxor (wrappingMul (len64 n) PRIME64_2) 0xFFFFFFFFFFFFFFFF)
      (secretSize - 75))

/-! ## The hash functions -/

/-- `XXH3_64bits_withSeed` on the `n` bytes `input 0, ..., input (n - 1)`. -/
@[expose] def xxh3_64Of (n : Nat) (input : Src) (seed : U64) : U64 :=
  if n = 0 then hash64Empty defaultSecret seed
  else if n ≤ 3 then hash64Small13 n input defaultSecret seed
  else if n ≤ 8 then hash64Small48 n input defaultSecret seed
  else if n ≤ 16 then hash64Small916 n input defaultSecret seed
  else if n ≤ 240 then hash64Medium n input defaultSecret seed
  else hash64Large n input (deriveSecret seed)

/-- `XXH3_128bits_withSeed` on the `n` bytes `input 0, ..., input (n - 1)`.
-/
@[expose] def xxh3_128Of (n : Nat) (input : Src) (seed : U64) : U128 :=
  if n = 0 then hash128Empty defaultSecret seed
  else if n ≤ 3 then hash128Small13 n input defaultSecret seed
  else if n ≤ 8 then hash128Small48 n input defaultSecret seed
  else if n ≤ 16 then hash128Small916 n input defaultSecret seed
  else if n ≤ 240 then hash128Medium n input defaultSecret seed
  else hash128Large n input (deriveSecret seed)

/-- `XXH3_64bits_withSeed(data, seed)`. -/
@[expose] def xxh3_64 (data : Bytes) (seed : U64) : U64 :=
  xxh3_64Of data.length (byteAt data) seed

/-- `XXH3_128bits_withSeed(data, seed)`. -/
@[expose] def xxh3_128 (data : Bytes) (seed : U64) : U128 :=
  xxh3_128Of data.length (byteAt data) seed

end Anneal.Xxh3

end
