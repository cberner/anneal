-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Spec
import Expected
import StepLemmas
import Anneal.FixedWidth.Exec

/-! Proof for the capture of `xxh3_avalanche` (body `0`) and `zero_pair` (body
`1`). Body `0` uses `verify_int_return` from the bundled
`Anneal.FixedWidth.Exec`, whose `simp` set evaluates the `wrapping_mul`
`sysrootCall` and the `i32` shift amounts. -/

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.FixedWidth
open StepLemmas (N im initStateV2_ok)

/-- `Spec.avalanche` in the `Anneal.FixedWidth` vocabulary. -/
def avalanche (x : U64) : U64 :=
  xorshift (wrappingMul (xorshift x 37) 0x165667919E3779F9) 32

/-- The vocabulary form computes `Spec.avalanche` on the bits. The steps are
propositional rewrites: checking them by `rfl` makes the kernel evaluate the
product with the large constant. -/
theorem toNat_avalanche (x : U64) : (avalanche x).toNat = Spec.avalanche x.toNat := by
  have h37 : 37 % 64 = 37 := Nat.mod_eq_of_lt (by decide)
  have h32 : 32 % 64 = 32 := Nat.mod_eq_of_lt (by decide)
  have hC : (0x165667919E3779F9 : U64).toNat = 0x165667919E3779F9 := by
    rw [ofNat_eq_bvOfNat, BitVec.toNat_ofNat]
  unfold avalanche xorshift Spec.avalanche Spec.xorshift
  rw [toNat_bxor, toNat_shr, toNat_wrappingMul, toNat_bxor, toNat_shr, hC, h37, h32]

theorem u64_val (y : U64) :
    u64 y = .scalar ⟨.i64, false, BitVec.ofNat 128 y.toNat⟩ := rfl

theorem avalanche_returns (q : Query)
    (hv : ValidEntryArgsV2 Captured.body_0 q) :
    WellFormedV2 (entryProgForBody Captured.program 0) q ∧
      ∀ b : BitVec 128, q.args = [.scalar ⟨.i64, false, b⟩] →
        BehaviorV2 (entryProgForBody Captured.program 0) q
          (.returned ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 (Spec.avalanche b.toNat)⟩,
            q.callerMem⟩) := by
  let ⟨x, ha⟩ := args_u64_of_checkArgs hv.2.1
  have h := verify_int_return (p := Captured.program) (body := Captured.body_0)
    (defId := 0) (fuel := 40) (r := u64 (avalanche x)) rfl (by decide) hv rfl
    ha (Nat.le_refl _) rfl (by simp) (by simp [avalanche, xorshift])
  refine ⟨h.1, fun b hb => ?_⟩
  have hx : u64 x = .scalar ⟨.i64, false, b⟩ := (List.cons.inj (ha.symm.trans hb)).1
  rw [u64_val] at hx
  cases hx
  have hb : (BitVec.ofNat 128 x.toNat).toNat = x.toNat :=
    Anneal.MirWp.bvZeroExtend_128_toNat x
  rw [hb, ← toNat_avalanche, ← u64_val]
  exact h.2.1

/-- `zero_pair` takes no arguments and returns `(0, 0)` in one step. -/
theorem zero_pair_wellFormed (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_1 q) :
    WellFormedV2 (entryProgForBody Captured.program 1) q := by
  have hArgs : q.args = [] := by
    cases hA : q.args with
    | nil => rfl
    | cons _ _ => have h := hValid.2.1; rw [hA] at h; cases h
  cases q with
  | mk args cm =>
    dsimp only at hArgs
    subst hArgs
    let P1 := entryProgForBody Captured.program 1
    let s₀ : State :=
      stateV2 (frameV2 1 0 0 [N]) cm (entryMemoryWithCaller cm)
    have hInit : initStateV2 P1 ⟨[], cm⟩ = .ok s₀ :=
      initStateV2_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl hValid
    have hRuns : RunsV2 P1 (fun o => o = .returned
        ⟨.tuple [StepLemmas.u8 0#128, StepLemmas.u8 0#128],
          extractReturnMemoryV2 cm (entryMemoryWithCaller cm) []⟩) s₀ :=
      runsV2_step (s' := stateV2 (frameV2 1 0 1
        [im (.tuple [StepLemmas.u8 0#128, StepLemmas.u8 0#128])]) cm
        (entryMemoryWithCaller cm)) rfl (runsV2_done rfl rfl)
    exact (wellFormed_and_behaviorV2_of_runsV2 hInit hRuns).1

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro defId body hFound
    match defId, hFound with
    | 0, hFound =>
      have hEq : Captured.body_0 = body := Option.some.inj hFound
      subst hEq
      exact ⟨hFound, rfl, fun q hValid _ => (avalanche_returns q hValid).1⟩
    | 1, hFound =>
      have hEq : Captured.body_1 = body := Option.some.inj hFound
      subst hEq
      exact ⟨hFound, rfl, fun q hValid _ => zero_pair_wellFormed q hValid⟩
    | _ + 2, hFound => cases hFound
  · exact ⟨rfl, fun q hValid => (avalanche_returns q hValid).2⟩

end Proof
