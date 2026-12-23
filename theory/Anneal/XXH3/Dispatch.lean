-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.XXH3.AVX2
public import Anneal.XXH3.AVX512
public import Anneal.XXH3.Neon

@[expose] public section
namespace Anneal.XXH3.Dispatch

/-!
# The two seeded digests under runtime dispatch

Use the feature priority of [the public entry points](https://github.com/cberner/xxh3/blob/9a1ebc79489fdd846c5bf73cee808c26bb9219ed/src/xxh3.rs#L185-L237).
The detector answers are independent, as in `onX86Machine`. Builds without
`std` use the compile-time target features as constant answers. Inputs of
at most 240 bytes use the common scalar formulas and bypass the large kernels.

These are theorems about the algorithm. The connection to the captured
entry points still requires execution and memory proofs for their MIR.
-/

/-- The CPU feature that the selected implementation needs, if any. -/
inductive X86Choice where
  | baseline
  | avx2
  | avx512f

def x86Choice (avx2 avx512f : Bool) : X86Choice :=
  if avx512f then .avx512f else if avx2 then .avx2 else .baseline

def detected (avx2 avx512f : Bool) : X86Choice → Bool
  | .baseline => true
  | .avx2 => avx2
  | .avx512f => avx512f

theorem x86_detected (avx2 avx512f : Bool) :
    detected avx2 avx512f (x86Choice avx2 avx512f) = true := by
  cases avx512f <;> cases avx2 <;> rfl

/-- Establish priority separately from hash equality. Swapping two
correct backends would be invisible in the returned bits. -/
theorem x86_priority (avx2 : Bool) :
    x86Choice avx2 true = .avx512f ∧ x86Choice true false = .avx2 ∧
      x86Choice false false = .baseline :=
  ⟨rfl, rfl, rfl⟩

noncomputable def x86Backend : X86Choice → Backend
  | .baseline => scalar
  | .avx2 => AVX2.backend
  | .avx512f => AVX512.backend

theorem x86_correct : ∀ req, (x86Backend req).Correct
  | .baseline => scalar_correct
  | .avx2 => AVX2.correct
  | .avx512f => AVX512.correct

def armBackend (neon : Bool) : Backend :=
  if neon then Neon.backend else scalar

theorem arm_correct : ∀ neon, (armBackend neon).Correct
  | false => scalar_correct
  | true => Neon.correct

def hash (b : Backend) (n data : Nat) (seed : BitVec 64) :
    Option (BitVec 64 × BitVec 128) :=
  if Nat.ble n 240 then
    let f := if Nat.ble n 16 then small64 else medium64
    let g := if Nat.ble n 16 then small128 else medium128
    some (BitVec.ofNat 64 (f n data seed.toNat),
      BitVec.ofNat 128 (g n data seed.toNat))
  else b.large n data seed

private theorem shortBranch (n : Nat) (f g : Nat → Nat → Nat → Nat)
    (data seed large : Nat) (short : Nat.ble n 240 = true) :
    (if Nat.ble n 16 then f else g) n data seed =
      (if Nat.ble n 16 then f n data seed
        else if Nat.ble n 240 then g n data seed else large) := by
  rw [short]
  cases Nat.ble n 16 <;> rfl

theorem hash_eq {b : Backend} (h : b.Correct) (n data : Nat) (seed : BitVec 64) :
    hash b n data seed = some (BitVec.ofNat 64 (digest64 n data seed.toNat),
      BitVec.ofNat 128 (digest128 n data seed.toNat)) := by
  unfold hash
  cases small : Nat.ble n 240 with
  | false => exact h.large n data seed ((InitLemmas.nat_ble_false_iff n 240).1 small)
  | true =>
    have lo : (if Nat.ble n 16 then small64 else medium64) n data seed.toNat =
        digest64 n data seed.toNat :=
      shortBranch n small64 medium64 data seed.toNat _ small
    have hi : (if Nat.ble n 16 then small128 else medium128) n data seed.toNat =
        digest128 n data seed.toNat :=
      shortBranch n small128 medium128 data seed.toNat _ small
    dsimp only
    rw [lo, hi]
    rfl

noncomputable def x86 (avx2 avx512f : Bool) (input : List UInt8) (seed : BitVec 64) :=
  hash (x86Backend (x86Choice avx2 avx512f)) input.length (littleEndian input) seed

def aarch64 (neon : Bool) (input : List UInt8) (seed : BitVec 64) :=
  hash (armBackend neon) input.length (littleEndian input) seed

theorem x86_eq_spec (avx2 avx512f : Bool) (input : List UInt8) (seed : BitVec 64) :
    x86 avx2 avx512f input seed =
      some (XXH3_64bits_withSeed input seed, XXH3_128bits_withSeed input seed) :=
  hash_eq (x86_correct (x86Choice avx2 avx512f)) input.length (littleEndian input) seed

theorem aarch64_eq_spec (neon : Bool) (input : List UInt8) (seed : BitVec 64) :
    aarch64 neon input seed =
      some (XXH3_64bits_withSeed input seed, XXH3_128bits_withSeed input seed) :=
  hash_eq (arm_correct neon) input.length (littleEndian input) seed

theorem agree (avx2 avx512f neon : Bool) (input : List UInt8) (seed : BitVec 64) :
    x86 avx2 avx512f input seed = aarch64 neon input seed :=
  (x86_eq_spec avx2 avx512f input seed).trans (aarch64_eq_spec neon input seed).symm

end Anneal.XXH3.Dispatch
end
