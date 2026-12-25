-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirSymExec.V2.Program.Arithmetic
public import Anneal.MirSymExec.V2.Program.Tags

public section

/-!
# Unsigned narrowing conversions

An unsigned source cannot take the negative-overflow branch. Prove both
remaining results against the memory-aware dispatcher, subject to the same
pair and error-enum checks as the captured operation.
-/

namespace Anneal.MirSymExec.V2.ProgramExec

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp

private theorem max_unsigned (w : IntWidth) :
    unsignedMaxInt w = Int.ofNat (intWidthModulus w - 1) := by
  cases w <;> rfl

private theorem above_max {w : IntWidth} {n : Nat} {test : Bool}
    (h : decide (n < intWidthModulus w) = test) :
    decide (unsignedMaxInt w < Int.ofNat n) = !test := by
  rw [max_unsigned]
  have he : Nat.succ (intWidthModulus w - 1) = intWidthModulus w := by
    cases w <;> rfl
  cases test with
  | true =>
    apply decide_eq_false
    intro hover
    have hn := (int_ofNat_lt_iff _ _).mp hover
    change Nat.succ (intWidthModulus w - 1) ≤ n at hn
    rw [he] at hn
    exact Nat.not_lt_of_ge hn (of_decide_eq_true h)
  | false =>
    apply decide_eq_true
    apply (int_ofNat_lt_iff _ _).mpr
    change Nat.succ (intWidthModulus w - 1) ≤ n
    rw [he]
    exact Nat.le_of_not_lt (of_decide_eq_false h)

@[expose] noncomputable def narrowResult (w : IntWidth) (e : EnumTy)
    (n : Nat) (test : Bool) : Val :=
  if test then .adtVal 0 (.tuple [scalarResult w n])
  else .adtVal 1 (.tuple [.tuple [.enumVal e 2]])

theorem try_unsigned {m : MemoryState} {s d : IntWidth} {x : BitVec 128}
    {l : AdtEnumLayout} {a b c : StructLayout} {e : EnumTy} {test : Bool}
    (hx : x.toNat < intWidthModulus s)
    (hp : intTryFromPairAdmitted s false d false = true)
    (he : enumAdmitted e = true)
    (hd : Trusted.MirAst.natListBeq e.discriminants [0, 1, 2, 3, 4, 5] = true)
    (h : decide (x.toNat < intWidthModulus d) = test) :
    execCoreCallOpWithMemOutcome m (.intTryFrom s false d false)
      [(.int s false, unsigned s x)]
      (.adtEnum l [.struct_ a [.int d false], .struct_ b [.struct_ c [.enum e]]]) =
        .ok (narrowResult d e x.toNat test) m := by
  have hw : (ScalarVal.mk s false x).wf = true := by
    dsimp only [ScalarVal.wf]
    rw [truncateBits_of_toNat_lt hx, beq_self_eq_true]
  have hs : IntWidth.beq s s = true := by cases s <;> rfl
  have hu : IntWidth.beq d d = true := by cases d <;> rfl
  have hn : decide (Int.ofNat x.toNat < 0) = false :=
    decide_eq_false (fun hv => Nat.not_lt_zero _ ((int_ofNat_lt_iff _ 0).mp hv))
  dsimp only [execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
    execAllocCoreCallInfallible, execCoreCallWithMemOutcome, execCoreCallOp,
    execIntTryFrom, unsigned]
  rw [hp, hw, hs, hu, he, hd, ite_bool_false rfl,
    decodeScalar_unsigned_of_lt hx, ite_bool_false rfl, hn, ite_bool_false rfl,
    above_max h]
  cases test with
  | false => rfl
  | true =>
    rw [evalIntToIntCast_unsigned, nat_mod_eq_of_lt hx]
    rfl

end Anneal.MirSymExec.V2.ProgramExec
