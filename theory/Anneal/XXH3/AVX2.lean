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
namespace Anneal.XXH3.AVX2

open Trusted.MirAst Trusted.MirSemantics

/-!
# AVX2 over two 256-bit halves of a stripe

These register executions start after the load and end before the store.
The two halves share neither lanes nor shuffle blocks. Reassemble them in
increasing address order, rejecting any fault or wrong-width result.
-/

noncomputable def lo (s : Stripe) : Val :=
  Simd.X86.pack [s.w0, s.w1, s.w2, s.w3]

noncomputable def hi (s : Stripe) : Val :=
  Simd.X86.pack [s.w4, s.w5, s.w6, s.w7]

noncomputable def combine (x y : Except FaultKind Val) : Option Stripe :=
  match Register.unpack x, Register.unpack y with
  | some [a, b, c, d], some [e, f, g, h] => some ⟨a, b, c, d, e, f, g, h⟩
  | _, _ => none

noncomputable def accumulate (a x k : Stripe) : Option Stripe :=
  combine (Simd.X86.accumulate false (lo a) (lo x) (lo k))
    (Simd.X86.accumulate false (hi a) (hi x) (hi k))

noncomputable def scramble (a k : Stripe) : Option Stripe :=
  combine (Simd.X86.scramble false (lo a) (lo k))
    (Simd.X86.scramble false (hi a) (hi k))

noncomputable def generate (seed : BitVec 64) (s : Stripe) : Option Stripe :=
  combine (Simd.X86.generate false (BitVecArith.neg seed) seed (lo s))
    (Simd.X86.generate false (BitVecArith.neg seed) seed (hi s))

/-- One register performs four ordered iterations of the scalar loop. -/
theorem fourSteps (a b c d x y z w k l m n : BitVec 64) :
    Simd.X86.accumulate false (Simd.X86.pack [a, b, c, d])
      (Simd.X86.pack [x, y, z, w]) (Simd.X86.pack [k, l, m, n]) =
      let p := scalarPair a b x y k l
      let q := scalarPair c d z w m n
      .ok (Simd.X86.pack [p.1, p.2, q.1, q.2]) := by
  simp only [Simd.X86.accumulate4, Register.step_eq, scalarPair_eq]

theorem accumulate_eq (a x k : Stripe) :
    accumulate a x k = some (accumulateStripe a x k) := by
  unfold accumulate combine lo hi
  simp only [Simd.X86.accumulate4, Register.unpack_ok, Register.step_eq]
  rfl

theorem scramble_eq (a k : Stripe) :
    scramble a k = some (scrambleStripe a k) := by
  unfold scramble combine lo hi
  simp only [Simd.X86.scramble4, Register.unpack_ok, Register.scramble_eq]
  rfl

theorem generate_eq (seed : BitVec 64) (s : Stripe) :
    generate seed s = some (seedStripe seed s) := by
  unfold generate combine lo hi
  simp only [Simd.X86.generate4, Register.unpack_ok]
  rfl

noncomputable def backend : Backend :=
  ⟨accumulate, scramble, generateSecret generate⟩

theorem correct : backend.Correct :=
  ⟨accumulate_eq, scramble_eq, generateSecret_eq generate_eq⟩

theorem large_eq_scalar (n data : Nat) (seed : BitVec 64) (long : 240 < n) :
    backend.large n data seed = scalar.large n data seed :=
  correct.eq_scalar n data seed long

end Anneal.XXH3.AVX2
end
