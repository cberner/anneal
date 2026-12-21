-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.XXH3.Secret
public import Anneal.XXH3.Large
public import Anneal.Simd.X86Exact

@[expose] public section
namespace Anneal.XXH3.Register

open Trusted.MirAst Trusted.MirSemantics Anneal.Core

/-!
# Crossing the register boundary

The x86 contracts consume MIR values and can fail. Project a successful
packed result back into the corresponding words, retaining the order of
the lanes. The proofs below only apply the projection to exact outputs
of the register kernels.
-/

noncomputable def words : List Val → Option (List (BitVec 64))
  | [] => some []
  | .scalar ⟨.i64, true, bits⟩ :: rest =>
    match words rest with
    | none => none
    | some xs => some (BitVec.ofNat 64 bits.toNat :: xs)
  | _ => none

noncomputable def unpack (result : Except FaultKind Val) : Option (List (BitVec 64)) :=
  match result with
  | .ok (.array vs) => words vs
  | _ => none

private theorem words_ok (xs : List (BitVec 64)) :
    words (xs.map Simd.X86.lane) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change words (.scalar ⟨.i64, true, bvZeroExtend 128 x⟩ ::
      xs.map Simd.X86.lane) = _
    have eq : BitVec.ofNat 64 (bvZeroExtend 128 x).toNat = x :=
      scalarToBv_bvToScalar .i64 true x
    rw [words, ih]
    dsimp only
    rw [eq]

theorem unpack_ok (xs : List (BitVec 64)) :
    unpack (.ok (Simd.X86.pack xs)) = some xs :=
  words_ok xs

theorem addHalves (z p : Nat) :
    BitVec.ofNat 64 (Nat.mod z (Nat.pow 2 32) * p) +
      BitVec.ofNat 64 (Nat.shiftLeft (Nat.shiftRight z 32 * p) 32) =
    BitVec.ofNat 64 (z * p) := by
  rw [ofNat_add, Nat.add_comm]
  exact splitMul z p

theorem step_eq (a x neighbor k : BitVec 64) :
    Simd.X86.step a x neighbor k = step a x neighbor k :=
  addProduct a neighbor _

theorem scramble_eq (a k : BitVec 64) :
    Simd.X86.scrambleWord a k = scrambleWord a k :=
  addHalves (Nat.xor (xorShift a.toNat 47) k.toNat) p32_1

end Anneal.XXH3.Register
end
