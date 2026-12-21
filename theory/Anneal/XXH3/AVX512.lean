-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.XXH3.Register

@[expose] public section
namespace Anneal.XXH3.AVX512

open Trusted.MirAst Trusted.MirSemantics

/-!
# AVX-512F over a full 512-bit stripe

One register spans all four shuffle blocks. The result must contain
exactly eight lanes even when the upper and lower halves differ.
-/

noncomputable def pack (s : Stripe) : Val :=
  Simd.X86.pack [s.w0, s.w1, s.w2, s.w3, s.w4, s.w5, s.w6, s.w7]

noncomputable def decode (result : Except FaultKind Val) : Option Stripe :=
  match Register.unpack result with
  | some [a, b, c, d, e, f, g, h] => some ⟨a, b, c, d, e, f, g, h⟩
  | _ => none

noncomputable def accumulate (a x k : Stripe) : Option Stripe :=
  decode (Simd.X86.accumulate true (pack a) (pack x) (pack k))

noncomputable def scramble (a k : Stripe) : Option Stripe :=
  decode (Simd.X86.scramble true (pack a) (pack k))

noncomputable def generate (seed : BitVec 64) (s : Stripe) : Option Stripe :=
  decode (Simd.X86.generate true (BitVecArith.neg seed) seed (pack s))

theorem accumulate_eq (a x k : Stripe) :
    accumulate a x k = some (accumulateStripe a x k) := by
  unfold accumulate decode pack
  simp only [Simd.X86.accumulate8, Register.unpack_ok, Register.step_eq]
  rfl

theorem scramble_eq (a k : Stripe) :
    scramble a k = some (scrambleStripe a k) := by
  unfold scramble decode pack
  simp only [Simd.X86.scramble8, Register.unpack_ok, Register.scramble_eq]
  rfl

theorem generate_eq (seed : BitVec 64) (s : Stripe) :
    generate seed s = some (seedStripe seed s) := by
  unfold generate decode pack
  simp only [Simd.X86.generate8, Register.unpack_ok]
  rfl

noncomputable def backend : Backend :=
  ⟨accumulate, scramble, generateSecret generate⟩

theorem correct : backend.Correct :=
  ⟨accumulate_eq, scramble_eq, generateSecret_eq generate_eq⟩

theorem large_eq_scalar (n data : Nat) (seed : BitVec 64) (long : 240 < n) :
    backend.large n data seed = scalar.large n data seed :=
  correct.eq_scalar n data seed long

end Anneal.XXH3.AVX512
end
