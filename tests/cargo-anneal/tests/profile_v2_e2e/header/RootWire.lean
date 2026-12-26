-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RootCast

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.KeyOrder Captured Anneal.MirWp.Borrowed
open Anneal.MirWp.ReadState

-- Describe the eight individually indexed bytes, independently of the
-- recursive implementation of integer serialization.
def digit (x j : Nat) : Val :=
  field .i8 (Nat.mod (Nat.div x (Nat.pow 256 j)) 256)

private theorem head (x : Nat) :
    byteValue (UInt8.ofNat (Nat.mod x 256)) = field .i8 (Nat.mod x 256) := by
  unfold byteValue field
  have h : Nat.mod x 256 < Nat.pow 2 8 := Nat.mod_lt _ (by decide : 0 < 256)
  rw [u8_toNat_ofNat_of_lt h]

private theorem next (x j : Nat) :
    digit (Nat.div x 256) j = digit x (j + 1) := by
  unfold digit
  have h : Nat.div (Nat.div x 256) (Nat.pow 256 j) = Nat.div x (256 * Nat.pow 256 j) :=
    Nat.div_div_eq_div_mul x 256 (Nat.pow 256 j)
  rw [h,nat_pow_succ,Nat.mul_comm 256]

private theorem digits (x : Nat) :
    (leBytesOfNat 8 x).map byteValue =
      ([0,1,2,3,4,5,6,7] : List Nat).map (digit x) := by
  dsimp only [leBytesOfNat,List.map]
  have start : ∀ n, byteValue (UInt8.ofNat (Nat.mod n 256)) = digit n 0 := by
    intro n
    unfold digit
    rw [head,show Nat.pow 256 0 = 1 from rfl,nat_div_one]
  simp only [start,next]

theorem wire_exact (x : Nat) :
    wire x = .array (([0,1,2,3,4,5,6,7] : List Nat).map (digit x)) :=
  congrArg Val.array (digits x)

end Branch
