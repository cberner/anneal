-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.XXH3.Backend

@[expose] public section
namespace Anneal.XXH3

/-!
# Secret generation in groups of eight words

The two x86 implementations add a seed and its wrapping negative in
alternating lanes. Four adjacent pairs are one AVX-512 operation or two
AVX2 operations. Reassemble the entire 192-byte result in the same
little-endian order as `deriveSecret`, without assuming a nonzero seed.
-/

def seedStripe (seed : BitVec 64) (s : Stripe) : Stripe :=
  let neg := BitVecArith.neg seed
  ⟨s.w0 + seed, s.w1 + neg, s.w2 + seed, s.w3 + neg,
   s.w4 + seed, s.w5 + neg, s.w6 + seed, s.w7 + neg⟩

def secretWord (pos : Nat) : BitVec 64 := BitVec.ofNat 64 (read64 secret pos)

def secretStripe (i : Nat) : Stripe :=
  ⟨secretWord (16 * i), secretWord (16 * i + 8),
   secretWord (16 * (i + 1)), secretWord (16 * (i + 1) + 8),
   secretWord (16 * (i + 2)), secretWord (16 * (i + 2) + 8),
   secretWord (16 * (i + 3)), secretWord (16 * (i + 3) + 8)⟩

def emitPair (i acc : Nat) (x y : BitVec 64) : Nat :=
  acc + Nat.shiftLeft (join x.toNat y.toNat) (128 * i)

def emitStripe (i acc : Nat) (s : Stripe) : Nat :=
  let a := emitPair i acc s.w0 s.w1
  let b := emitPair (i + 1) a s.w2 s.w3
  let c := emitPair (i + 2) b s.w4 s.w5
  emitPair (i + 3) c s.w6 s.w7

def seedRound (generate : BitVec 64 → Stripe → Option Stripe)
    (seed : BitVec 64) (j : Nat) (prev : Option Nat) : Option Nat :=
  match prev with
  | none => none
  | some acc =>
    match generate seed (secretStripe (4 * j)) with
    | none => none
    | some s => some (emitStripe (4 * j) acc s)

def generateSecret (generate : BitVec 64 → Stripe → Option Stripe)
    (seed : BitVec 64) : Option Nat :=
  rounds 3 (some 0) (seedRound generate seed)

private def derivePair (seed : BitVec 64) (i acc : Nat) : Nat :=
  let x := add (read64 secret (16 * i)) seed.toNat
  let y := sub (read64 secret (16 * i + 8)) seed.toNat
  acc + Nat.shiftLeft (join x y) (128 * i)

private theorem secretWord_nat (pos : Nat) :
    (secretWord pos).toNat = read64 secret pos :=
  Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos 64))

private theorem oddWord (x seed : BitVec 64) :
    (x + BitVecArith.neg seed).toNat = sub x.toNat seed.toNat := by
  rw [← BitVecArith.sub_eq_add_neg, BitVec.toNat_sub]
  unfold sub
  rw [Nat.add_sub_assoc (Nat.le_of_lt seed.isLt) x.toNat, Nat.add_comm]
  rfl

private theorem pair_eq (seed : BitVec 64) (i acc : Nat) :
    emitPair i acc (secretWord (16 * i) + seed)
      (secretWord (16 * i + 8) + BitVecArith.neg seed) =
    derivePair seed i acc := by
  unfold emitPair
  rw [BitVec.toNat_add, oddWord, secretWord_nat, secretWord_nat]
  rfl

private theorem stripe_eq (seed : BitVec 64) (i acc : Nat) :
    emitStripe i acc (seedStripe seed (secretStripe i)) =
      derivePair seed (i + 3) (derivePair seed (i + 2)
        (derivePair seed (i + 1) (derivePair seed i acc))) := by
  dsimp only [emitStripe, seedStripe, secretStripe]
  rw [pair_eq, pair_eq, pair_eq, pair_eq]

private theorem fourRounds (f : Nat → Nat → Nat) (j : Nat) :
    f (4 * j + 3) (f (4 * j + 2) (f (4 * j + 1) (f (4 * j)
      (rounds (4 * j) 0 f)))) = rounds (4 * (j + 1)) 0 f :=
  rfl

private theorem groups_eq {generate : BitVec 64 → Stripe → Option Stripe}
    (ok : ∀ seed s, generate seed s = some (seedStripe seed s))
    (seed : BitVec 64) (count : Nat) :
    rounds count (some 0) (seedRound generate seed) =
      some (rounds (4 * count) 0 (derivePair seed)) := by
  induction count with
  | zero => rfl
  | succ j ih =>
    change seedRound generate seed j (rounds j (some 0) (seedRound generate seed)) = _
    rw [ih]
    unfold seedRound
    dsimp only
    rw [ok]
    dsimp only
    rw [stripe_eq, fourRounds (derivePair seed) j]

theorem generateSecret_eq {generate : BitVec 64 → Stripe → Option Stripe}
    (ok : ∀ seed s, generate seed s = some (seedStripe seed s))
    (seed : BitVec 64) :
    generateSecret generate seed = some (deriveSecret seed.toNat) :=
  groups_eq ok seed 3

end Anneal.XXH3
end
