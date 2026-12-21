-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.NotationExtra
public import Init.Data.BitVec.BasicAux
public import Init.Data.UInt.BasicAux
public import Init.Data.Nat.Bitwise.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.List.Basic

@[expose] public section

namespace Anneal.XXH3

/-!
# XXH3 with a 64-bit seed

This is a scalar reference model of the XXH3 algorithm in the
[xxHash specification](https://github.com/Cyan4973/xxHash/blob/e626a72bc2321cd320e953a0ccf1584cad60f363/doc/xxhash_spec.md)
by Yann Collet and Adrien Wu. It has no dependencies on MIR or Rust.

Integers represent byte strings in little-endian order. We keep the length
separately, so a trailing zero byte counts. All offsets below are in bytes.
A product of two 64-bit words has up to 128 bits. We take the low 64 bits
at wrapping arithmetic operations and retain both halves at wide products.
-/

def p32_1 : Nat := 0x9E3779B1
def p32_2 : Nat := 0x85EBCA77
def p32_3 : Nat := 0xC2B2AE3D
def p64_1 : Nat := 0x9E3779B185EBCA87
def p64_2 : Nat := 0xC2B2AE3D27D4EB4F
def p64_3 : Nat := 0x165667B19E3779F9
def p64_4 : Nat := 0x85EBCA77C2B2AE63
def p64_5 : Nat := 0x27D4EB2F165667C5
def mx1 : Nat := 0x165667919E3779F9
def mx2 : Nat := 0x9FB21C651E98DF25

def low (x : Nat) : Nat := Nat.mod x (Nat.pow 2 64)
def high (x : Nat) : Nat := Nat.shiftRight x 64
def low32 (x : Nat) : Nat := Nat.mod x (Nat.pow 2 32)
def mul (a b : Nat) : Nat := low (a * b)
def add (a b : Nat) : Nat := low (a + b)
/-- For word operands the added modulus rules out natural underflow. -/
def sub (a b : Nat) : Nat := low (a + Nat.pow 2 64 - b)
def join (lo hi : Nat) : Nat := lo + Nat.shiftLeft hi 64

def read64 (x i : Nat) : Nat := low (Nat.shiftRight x (8 * i))
def read32 (x i : Nat) : Nat := low32 (Nat.shiftRight x (8 * i))
def byte (x i : Nat) : Nat := Nat.mod (Nat.shiftRight x (8 * i)) 256

def littleEndian (bs : List UInt8) : Nat :=
  bs.foldr (fun b rest => b.toNat + 256 * rest) 0

def rounds {α : Type} (count : Nat) (init : α)
    (step : Nat → α → α) : α :=
  @Nat.rec (fun _ => α) init step count

def swap (width x : Nat) : Nat :=
  rounds width 0 (fun i acc => 256 * acc + byte x i)

def rotate (x k : Nat) : Nat :=
  low (Nat.shiftLeft x k) + Nat.shiftRight x (64 - k)

def xorShift (x k : Nat) : Nat := Nat.xor x (Nat.shiftRight x k)

def avalanche (x : Nat) : Nat :=
  xorShift (mul (xorShift x 37) mx1) 32

def avalanche64 (x : Nat) : Nat :=
  let x := mul (xorShift x 33) p64_2
  let x := mul (xorShift x 29) p64_3
  xorShift x 32

def foldProduct (x y : Nat) : Nat :=
  let p := x * y
  Nat.xor (low p) (high p)

/-- Default 192-byte secret, grouped as little-endian words. -/
def secret : Nat :=
  List.foldr join 0 [
    0xbe4ba423396cfeb8, 0x1cad21f72c81017c, 0xdb979083e96dd4de,
    0x1f67b3b7a4a44072, 0x78e5c0cc4ee679cb, 0x2172ffcc7dd05a82,
    0x8e2443f7744608b8, 0x4c263a81e69035e0, 0xcb00c391bb52283c,
    0xa32e531b8b65d088, 0x4ef90da297486471, 0xd8acdea946ef1938,
    0x3f349ce33f76faa8, 0x1d4f0bc7c7bbdcf9, 0x3159b4cd4be0518a,
    0x647378d9c97e9fc8, 0xc3ebd33483acc5ea, 0xeb6313faffa081c5,
    0x49daf0b751dd0d17, 0x9e68d429265516d3, 0xfca1477d58be162b,
    0xce31d07ad1b8f88f, 0x280416958f3acb45, 0x7e404bbbcafbd7af]

/-- Add the seed to even words and subtract it from odd words. -/
def deriveSecret (seed : Nat) : Nat :=
  rounds 12 0 fun i acc =>
    let x := add (read64 secret (16 * i)) seed
    let y := sub (read64 secret (16 * i + 8)) seed
    acc + Nat.shiftLeft (join x y) (128 * i)

/-! ## Small inputs, 0 to 16 bytes -/

def flip (offset : Nat) : Nat :=
  Nat.xor (read64 secret offset) (read64 secret (offset + 8))

def flip32 (offset : Nat) : Nat :=
  Nat.xor (read32 secret offset) (read32 secret (offset + 4))

def combine (n data : Nat) : Nat :=
  byte data (n - 1) + 256 * n + Nat.shiftLeft (byte data 0) 16 +
    Nat.shiftLeft (byte data (Nat.div n 2)) 24

def modifiedSeed (seed : Nat) : Nat :=
  Nat.xor seed (Nat.shiftLeft (swap 4 seed) 32)

def small64 (n data seed : Nat) : Nat :=
  if Nat.beq n 0 then avalanche64 (Nat.xor seed (flip 56))
  else if Nat.ble n 3 then
    avalanche64 (Nat.xor (add (flip32 0) seed) (combine n data))
  else if Nat.ble n 8 then
    let pair := read32 data (n - 4) + Nat.shiftLeft (read32 data 0) 32
    let v := Nat.xor (sub (flip 8) (modifiedSeed seed)) pair
    let v := Nat.xor (Nat.xor v (rotate v 49)) (rotate v 24)
    let v := mul v mx2
    xorShift (mul (Nat.xor v (Nat.shiftRight v 35 + n)) mx2) 28
  else
    let a := Nat.xor (add (flip 24) seed) (read64 data 0)
    let b := Nat.xor (sub (flip 40) seed) (read64 data (n - 8))
    avalanche (low (n + swap 8 a + b + foldProduct a b))

def small128 (n data seed : Nat) : Nat :=
  if Nat.beq n 0 then
    join (avalanche64 (Nat.xor seed (flip 64)))
      (avalanche64 (Nat.xor seed (flip 80)))
  else if Nat.ble n 3 then
    let z := swap 4 (combine n data)
    let rot := low32 (Nat.shiftLeft z 13) + Nat.shiftRight z 19
    join (small64 n data seed) (avalanche64 (Nat.xor (sub (flip32 8) seed) rot))
  else if Nat.ble n 8 then
    let pair := read32 data 0 + Nat.shiftLeft (read32 data (n - 4)) 32
    let val := Nat.xor (add (flip 16) (modifiedSeed seed)) pair
    let p := val * (p64_1 + 4 * n)
    let hi := add (high p) (2 * low p)
    let lo := Nat.xor (low p) (Nat.shiftRight hi 3)
    join (xorShift (mul (xorShift lo 35) mx2) 28) (avalanche hi)
  else
    let last := read64 data (n - 8)
    let a := Nat.xor (sub (flip 32) seed) (Nat.xor (read64 data 0) last)
    let b := Nat.xor (add (flip 48) seed) last
    let p := a * p64_1
    let hi := low (high p + b + low32 b * (p32_2 - 1))
    let lo := Nat.xor (add (low p) (Nat.shiftLeft (n - 1) 54)) (swap 8 hi)
    let product := join lo hi * p64_2
    join (avalanche (low product)) (avalanche (low (high product)))

/-! ## Medium inputs, 17 to 240 bytes -/

def mix (data pos key seed : Nat) : Nat :=
  foldProduct (Nat.xor (read64 data pos) (add (read64 secret key) seed))
    (Nat.xor (read64 data (pos + 8)) (sub (read64 secret (key + 8)) seed))

def medium64 (n data seed : Nat) : Nat :=
  let start := mul n p64_1
  if Nat.ble n 128 then
    let count := Nat.div (n + 31) 32
    avalanche (rounds count start fun j acc =>
      let i := count - 1 - j
      low (acc + mix data (16 * i) (32 * i) seed +
        mix data (n - 16 * i - 16) (32 * i + 16) seed))
  else
    let first := rounds 8 start fun i acc =>
      add acc (mix data (16 * i) (16 * i) seed)
    let rest := rounds (Nat.div n 16 - 8) (avalanche first) fun i acc =>
      add acc (mix data (128 + 16 * i) (3 + 16 * i) seed)
    avalanche (add rest (mix data (n - 16) 119 seed))

def mixPair (data pos₁ pos₂ key seed : Nat)
    (acc : Nat × Nat) : Nat × Nat :=
  let sum := fun pos => add (read64 data pos) (read64 data (pos + 8))
  (Nat.xor (add acc.1 (mix data pos₁ key seed)) (sum pos₂),
   Nat.xor (add acc.2 (mix data pos₂ (key + 16) seed)) (sum pos₁))

def medium128 (n data seed : Nat) : Nat :=
  let start := (mul n p64_1, 0)
  let acc :=
    if Nat.ble n 128 then
      let count := Nat.div (n + 31) 32
      rounds count start fun j pair =>
        let i := count - 1 - j
        mixPair data (16 * i) (n - 16 * i - 16) (32 * i) seed pair
    else
      let first := rounds 4 start fun i pair =>
        mixPair data (32 * i) (32 * i + 16) (32 * i) seed pair
      let init := (avalanche first.1, avalanche first.2)
      let rest := rounds (Nat.div n 32 - 4) init fun i pair =>
        mixPair data (128 + 32 * i) (144 + 32 * i) (3 + 32 * i) seed pair
      mixPair data (n - 16) (n - 32) 103 (sub 0 seed) rest
  let lo := add acc.1 acc.2
  let hi := low (acc.1 * p64_1 + acc.2 * p64_4 + sub n seed * p64_2)
  join (avalanche lo) (sub 0 (avalanche hi))

/-! ## Large inputs, above 240 bytes -/

def initialLane (i : Nat) : Nat :=
  match i with
  | 0 => p32_3
  | 1 => p64_1
  | 2 => p64_2
  | 3 => p64_3
  | 4 => p64_4
  | 5 => p32_2
  | 6 => p64_5
  | _ => p32_1

/-- Each lane receives the neighboring input word and the product of its
own keyed 32-bit halves. No update depends on another accumulator. -/
def accumulate (data key pos offset i acc : Nat) : Nat :=
  let x := Nat.xor (read64 data (pos + 8 * i)) (read64 key (offset + 8 * i))
  let neighbor := read64 data (pos + 8 * Nat.xor i 1)
  Nat.mod (Nat.add acc (neighbor + low32 x * Nat.shiftRight x 32))
    (Nat.pow 2 64)

/-- Reserve the final stripe even for exact multiples of 64. Scramble after
each complete 1024-byte block that precedes that stripe. -/
def lane (n data key i : Nat) : Nat :=
  let acc := rounds (Nat.div (n - 1) 64) (initialLane i) fun j old =>
    let stripe := Nat.mod j 16
    let x := accumulate data key (64 * j) (8 * stripe) i old
    if Nat.beq stripe 15 then
      mul (Nat.xor (xorShift x 47) (read64 key (128 + 8 * i))) p32_1
    else x
  accumulate data key (n - 64) 121 i acc

def merge (n data key start offset : Nat) : Nat :=
  let keyed := fun i =>
    Nat.xor (lane n data key i) (read64 key (offset + 8 * i))
  avalanche (rounds 4 start fun j acc =>
    add acc (foldProduct (keyed (2 * j)) (keyed (2 * j + 1))))

/-- Digest of n little-endian bytes packed into a natural number. -/
def digest64 (n data seed : Nat) : Nat :=
  if Nat.ble n 16 then small64 n data seed
  else if Nat.ble n 240 then medium64 n data seed
  else merge n data (deriveSecret seed) (mul n p64_1) 11

def digest128 (n data seed : Nat) : Nat :=
  if Nat.ble n 16 then small128 n data seed
  else if Nat.ble n 240 then medium128 n data seed
  else
    let key := deriveSecret seed
    join (merge n data key (mul n p64_1) 11)
      (merge n data key (Nat.pow 2 64 - 1 - mul n p64_2) 117)

/-- Seeded XXH3-64 for an arbitrary byte sequence. -/
def XXH3_64bits_withSeed (input : List UInt8) (seed : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (digest64 input.length (littleEndian input) seed.toNat)

/-- Seeded XXH3-128, with the first output word in the low 64 bits. -/
def XXH3_128bits_withSeed (input : List UInt8) (seed : BitVec 64) :
    BitVec 128 :=
  BitVec.ofNat 128 (digest128 input.length (littleEndian input) seed.toNat)

-- Select each branch before computing the secret. A single definitional
-- equality here expands the entire symbolic avalanche during kernel replay.
private theorem emptyKey :
    flip 56 = Nat.xor 0x4C263A81E69035E0 0xCB00C391BB52283C := rfl

/-- Both secret offsets reduce to constants independently of the seed. -/
theorem empty64 (seed : BitVec 64) :
    XXH3_64bits_withSeed [] seed =
      BitVec.ofNat 64 (avalanche64 (Nat.xor seed.toNat
        (Nat.xor 0x4C263A81E69035E0 0xCB00C391BB52283C))) := by
  unfold XXH3_64bits_withSeed digest64
  rw [ite_eq_left (show Nat.ble ([] : List UInt8).length 16 = true from rfl)]
  unfold small64
  rw [ite_eq_left (show Nat.beq ([] : List UInt8).length 0 = true from rfl), emptyKey]

end Anneal.XXH3
end
