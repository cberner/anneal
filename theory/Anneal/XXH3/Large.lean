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
public import Anneal.InitLemmas

@[expose] public section
namespace Anneal.XXH3

/-!
# Large-input execution by complete stripes

The reference `lane` computes one accumulator from start to finish. Here a
single loop carries all eight accumulators. After every 16 ordinary stripes
it scrambles the entire state. A separate final stripe ends at the last
byte, even when it overlaps a preceding stripe. The proof relates those
two schedules for arbitrary lengths, data, seeds and backend choices.

The packed input and secret are mathematical byte strings. This theorem
does not discharge Rust's slice bounds or the validity of raw accesses.
-/

def readStripe (data pos : Nat) : Stripe :=
  Stripe.ofFn fun i => BitVec.ofNat 64 (read64 data (pos + 8 * i))

private theorem eight (P : Nat → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) :
    ∀ i, i < 8 → P i
  | 0, _ => h0
  | 1, _ => h1
  | 2, _ => h2
  | 3, _ => h3
  | 4, _ => h4
  | 5, _ => h5
  | 6, _ => h6
  | 7, _ => h7
  | i + 8, h => False.elim (Nat.not_lt_of_le (Nat.le_add_left 8 i) h)

theorem Stripe.get_ofFn (f : Nat → BitVec 64) :
    ∀ i, i < 8 → (Stripe.ofFn f).get i = f i :=
  eight _ rfl rfl rfl rfl rfl rfl rfl rfl

private theorem neighbor_lt : ∀ i, i < 8 → Nat.xor i 1 < 8 :=
  eight _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem readStripe_get (data pos i : Nat) (hi : i < 8) :
    ((readStripe data pos).get i).toNat = read64 data (pos + 8 * i) := by
  unfold readStripe
  rw [Stripe.get_ofFn _ i hi, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos 64))

theorem accumulateStripe_get (a : Stripe) (data key pos offset i : Nat)
    (hi : i < 8) :
    ((accumulateStripe a (readStripe data pos) (readStripe key offset)).get i).toNat =
      accumulate data key pos offset i (a.get i).toNat := by
  unfold accumulateStripe
  rw [Stripe.get_ofFn _ i hi]
  unfold step
  rw [readStripe_get _ _ i hi, readStripe_get _ _ i hi,
    readStripe_get _ _ _ (neighbor_lt i hi)]
  rfl

private theorem scrambleNat (a k : BitVec 64) :
    (scrambleWord a k).toNat = mul (Nat.xor (xorShift a.toNat 47) k.toNat) p32_1 :=
  BitVec.toNat_ofNat 64 _

theorem scrambleStripe_get (a : Stripe) (key i : Nat) (hi : i < 8) :
    ((scrambleStripe a (readStripe key 128)).get i).toNat =
      mul (Nat.xor (xorShift (a.get i).toNat 47) (read64 key (128 + 8 * i))) p32_1 := by
  unfold scrambleStripe
  rw [Stripe.get_ofFn _ i hi]
  rw [scrambleNat, readStripe_get _ _ i hi]

def initial : Stripe := Stripe.ofFn fun i => BitVec.ofNat 64 (initialLane i)

private theorem initial_get : ∀ i, i < 8 → (initial.get i).toNat = initialLane i :=
  eight _ rfl rfl rfl rfl rfl rfl rfl rfl

def Backend.round (b : Backend) (data key j : Nat) (a : Option Stripe) :
    Option Stripe :=
  let stripe := Nat.mod j 16
  match a with
  | none => none
  | some s =>
    match b.accum s (readStripe data (64 * j)) (readStripe key (8 * stripe)) with
    | none => none
    | some t =>
      if Nat.beq stripe 15 then b.scramble t (readStripe key 128)
      else some t

def Backend.run (b : Backend) (n data key : Nat) : Option Stripe :=
  match rounds (Nat.div (n - 1) 64) (some initial) (b.round data key) with
  | none => none
  | some s => b.accum s (readStripe data (n - 64)) (readStripe key 121)

private def referenceRound (data key i j old : Nat) : Nat :=
  let stripe := Nat.mod j 16
  let x := accumulate data key (64 * j) (8 * stripe) i old
  if Nat.beq stripe 15 then
    mul (Nat.xor (xorShift x 47) (read64 key (128 + 8 * i))) p32_1
  else x

private theorem reference_false (data key i j old : Nat)
    (h : Nat.beq (Nat.mod j 16) 15 = false) :
    referenceRound data key i j old =
      accumulate data key (64 * j) (8 * Nat.mod j 16) i old := by
  unfold referenceRound
  dsimp only
  rw [h]
  rfl

private theorem reference_true (data key i j old : Nat)
    (h : Nat.beq (Nat.mod j 16) 15 = true) :
    referenceRound data key i j old =
      mul (Nat.xor (xorShift
        (accumulate data key (64 * j) (8 * Nat.mod j 16) i old) 47)
        (read64 key (128 + 8 * i))) p32_1 :=
  Anneal.InitLemmas.ite_true_of h

private theorem rounds_ok {b : Backend} (h : b.Correct) (data key count : Nat) :
    ∃ s, rounds count (some initial) (b.round data key) = some s ∧
      ∀ i, i < 8 → (s.get i).toNat =
        rounds count (initialLane i) (referenceRound data key i) := by
  induction count with
  | zero => exact ⟨_, rfl, initial_get⟩
  | succ j ih =>
    let ⟨s, hs, lanes⟩ := ih
    change ∃ t, b.round data key j
      (rounds j (some initial) (b.round data key)) = some t ∧ _
    rw [hs]
    unfold Backend.round
    dsimp only
    rw [h.accum]
    dsimp only
    cases test : Nat.beq (Nat.mod j 16) 15 with
    | false =>
      refine ⟨_, rfl, ?_⟩
      intro i hi
      change _ = referenceRound data key i j _
      exact (accumulateStripe_get _ _ _ _ _ i hi).trans
        ((congrArg (accumulate data key (64 * j) (8 * Nat.mod j 16) i)
          (lanes i hi)).trans (reference_false _ _ _ _ _ test).symm)
    | true =>
      rw [Anneal.InitLemmas.ite_true_of (rfl : true = true), h.scramble]
      refine ⟨_, rfl, ?_⟩
      intro i hi
      change _ = referenceRound data key i j _
      have stripe := (accumulateStripe_get s data key (64 * j)
        (8 * Nat.mod j 16) i hi).trans
          (congrArg (accumulate data key (64 * j) (8 * Nat.mod j 16) i)
            (lanes i hi))
      exact (scrambleStripe_get _ _ i hi).trans
        ((congrArg (fun x => mul (Nat.xor (xorShift x 47)
          (read64 key (128 + 8 * i))) p32_1) stripe).trans
            (reference_true _ _ _ _ _ test).symm)

/-- All eight results are produced by a single successful execution. -/
theorem Backend.Correct.run {b : Backend} (h : b.Correct) (n data key : Nat) :
    ∃ s, b.run n data key = some s ∧
      ∀ i, i < 8 → (s.get i).toNat = lane n data key i := by
  let ⟨s, hs, lanes⟩ := rounds_ok h data key (Nat.div (n - 1) 64)
  unfold Backend.run
  rw [hs]
  dsimp only
  rw [h.accum]
  refine ⟨_, rfl, ?_⟩
  intro i hi
  rw [accumulateStripe_get _ _ _ _ _ i hi, lanes i hi]
  rfl

def mixAt (get : Nat → Nat) (key offset j acc : Nat) : Nat :=
  let keyed := fun i => Nat.xor (get i) (read64 key (offset + 8 * i))
  add acc (foldProduct (keyed (2 * j)) (keyed (2 * j + 1)))

def mergeStripe (s : Stripe) (key start offset : Nat) : Nat :=
  avalanche (rounds 4 start (mixAt (fun i => (s.get i).toNat) key offset))

private theorem mix_eq {f g : Nat → Nat} (eq : ∀ i, i < 8 → f i = g i)
    (key offset start j : Nat) (bound : j ≤ 4) :
    rounds j start (mixAt f key offset) = rounds j start (mixAt g key offset) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have odd : 2 * j + 1 < 8 := Nat.mul_le_mul_left 2 bound
    have even := Nat.lt_trans (Nat.lt_succ_self _) odd
    change mixAt f key offset j (rounds j start (mixAt f key offset)) =
      mixAt g key offset j (rounds j start (mixAt g key offset))
    rw [ih (Nat.le_of_succ_le bound)]
    unfold mixAt
    dsimp only
    rw [eq _ even, eq _ odd]

theorem mergeStripe_eq {s : Stripe} {n data key : Nat}
    (lanes : ∀ i, i < 8 → (s.get i).toNat = lane n data key i) (start offset : Nat) :
    mergeStripe s key start offset = merge n data key start offset :=
  congrArg avalanche (mix_eq (f := fun i => (s.get i).toNat)
    (g := lane n data key) lanes key offset start 4 (Nat.le_refl 4))

/-- The 64-bit hash and the low word of the 128-bit hash share a merge
for long inputs. The high word uses the other secret window. -/
def Backend.large (b : Backend) (n data : Nat) (seed : BitVec 64) :
    Option (BitVec 64 × BitVec 128) :=
  match b.generate seed with
  | none => none
  | some key =>
    match b.run n data key with
    | none => none
    | some s =>
      let lo := mergeStripe s key (mul n p64_1) 11
      let hi := mergeStripe s key (Nat.pow 2 64 - 1 - mul n p64_2) 117
      some (BitVec.ofNat 64 lo, BitVec.ofNat 128 (join lo hi))

-- Select the length branches before substituting any digest. Keeping the
-- two rewrites separate avoids reducing symbolic avalanches during replay.
private theorem longBranch (n small medium large : Nat) (long : 240 < n) :
    (if Nat.ble n 16 then small else if Nat.ble n 240 then medium else large) =
      large := by
  have h16 := InitLemmas.nat_ble_false (Nat.lt_trans (by decide : 16 < 240) long)
  have h240 := InitLemmas.nat_ble_false long
  rw [h16, h240]
  rfl

theorem digest64_long {n : Nat} (data seed : Nat) (long : 240 < n) :
    digest64 n data seed = merge n data (deriveSecret seed) (mul n p64_1) 11 :=
  longBranch n (small64 n data seed) (medium64 n data seed) _ long

theorem digest128_long {n : Nat} (data seed : Nat) (long : 240 < n) :
    digest128 n data seed = join (merge n data (deriveSecret seed) (mul n p64_1) 11)
      (merge n data (deriveSecret seed) (Nat.pow 2 64 - 1 - mul n p64_2) 117) :=
  longBranch n (small128 n data seed) (medium128 n data seed) _ long

theorem Backend.Correct.large {b : Backend} (h : b.Correct)
    (n data : Nat) (seed : BitVec 64) (long : 240 < n) :
    b.large n data seed = some (BitVec.ofNat 64 (digest64 n data seed.toNat),
      BitVec.ofNat 128 (digest128 n data seed.toNat)) := by
  let ⟨s, runOk, lanes⟩ := h.run n data (deriveSecret seed.toNat)
  unfold Backend.large
  rw [h.generate]
  dsimp only
  rw [runOk]
  dsimp only
  rw [mergeStripe_eq lanes _ 11, mergeStripe_eq lanes _ 117]
  rw [digest64_long _ _ long, digest128_long _ _ long]

/-- The scalar control case in the same interface as the vector backends. -/
def scalar : Backend :=
  ⟨fun a x k => some (accumulateStripe a x k),
    fun a k => some (scrambleStripe a k),
    fun seed => some (deriveSecret seed.toNat)⟩

theorem scalar_correct : scalar.Correct :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem Backend.Correct.eq_scalar {b : Backend} (h : b.Correct)
    (n data : Nat) (seed : BitVec 64) (long : 240 < n) :
    b.large n data seed = scalar.large n data seed :=
  (h.large n data seed long).trans (scalar_correct.large n data seed long).symm

end Anneal.XXH3
end
