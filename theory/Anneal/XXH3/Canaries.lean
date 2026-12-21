-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.XXH3
public import Anneal.WordProof.Canaries
public import Anneal.MirSymExec.V2.Canaries.GetU64

@[expose] public section

namespace Anneal.XXH3.Empty

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.WordProof
open Anneal.WordProof.Canaries Anneal.MirSymExec.V2.Canaries.GetU64

/-!
# The empty-input branch

`hash64_0` reads words 7 and 8 from the default secret, xors each into
the seed and applies XXH64's avalanche. Check the two fixed reads in the
captured `get_u64` body. Then prove the residual scalar MIR for every seed.
-/

/-- The first 72 bytes suffice for both reads. The second ends exactly
at the slice boundary. -/
def memory : CallerMemory :=
  ⟨[{ allocId := 1, alignLog2 := 0, mutability := .shared
      bytes := (LeBytes.toLeBytesAux 72 secret).map
        (fun b => .init (UInt8.ofBitVec b) none) }]⟩

def readQuery (i : Nat) : Query :=
  { args := [.slicePtr ⟨some 1, 0, .isize⟩ 72, usizeVal i], callerMem := memory }

def Read (i n : Nat) : Prop :=
  execProgV2 prog 64 (readQuery i)
    (fun o => o = .returned ⟨Word.val .i64 (BitVec.ofNat 64 n), memory⟩)

theorem word7 : Read 7 0x4C263A81E69035E0 := by rfl
theorem word8 : Read 8 0xCB00C391BB52283C := by rfl

def xorKey (k : Nat) : StatementKind :=
  .assign ⟨1, []⟩ (.binaryOp .bitXor (.copy ⟨1, []⟩) (constant k))

def scalarBody (k₁ k₂ : Nat) : Body :=
  { identity := "rust-path-v1::hash64_0"
    argumentCount := 1
    locals := List.replicate 12 u64
    basicBlocks := [
      multiply ([xorKey k₁, xorKey k₂] ++ Anneal.WordProof.Canaries.mix 2 33)
        4 0xC2B2AE3D27D4EB4F 1,
      multiply (resume 4 ++ Anneal.WordProof.Canaries.mix 6 29) 8 0x165667B19E3779F9 2,
      finish 8] }

def combineWords (seed : Word.U64) : Word.U64 :=
  let x := Word.xor (Word.xor seed (BitVec.ofNat 64 0x4C263A81E69035E0))
    (BitVec.ofNat 64 0xCB00C391BB52283C)
  let x := Word.wrappingMul (Word.xorShift x 33) (BitVec.ofNat 64 0xC2B2AE3D27D4EB4F)
  let x := Word.wrappingMul (Word.xorShift x 29) (BitVec.ofNat 64 0x165667B19E3779F9)
  Word.xorShift x 32

theorem scale (x : Word.U64) (k : Nat) (c : Word.U64) (hk : Nat.mod k 64 = k) :
    (Word.wrappingMul (Word.xorShift x k) c).toNat =
      mul (xorShift x.toNat k) c.toNat := by
  unfold Word.wrappingMul Word.xorShift Word.xor Word.shr
  rw [BitVec.toNat_mul, BitVec.toNat_xor, BitVec.toNat_ushr, hk]
  rfl

theorem endMix (x : Word.U64) :
    (Word.xorShift x 32).toNat = xorShift x.toNat 32 := rfl

theorem combineWords_spec (seed : Word.U64) :
    combineWords seed = XXH3_64bits_withSeed [] seed := by
  have h1 : Nat.mod 33 64 = 33 := rfl
  have h2 : Nat.mod 29 64 = 29 := rfl
  have h : (combineWords seed).toNat = avalanche64
      (Nat.xor seed.toNat (Nat.xor 0x4C263A81E69035E0 0xCB00C391BB52283C)) := by
    unfold combineWords
    simp only [endMix, scale _ 29 _ h2, scale _ 33 _ h1,
      Word.xor, BitVec.toNat_xor, NatBitwise.xor_assoc]
    rfl
  exact (Core.ofNat_toNat_self (combineWords seed)).symm.trans
    ((congrArg (BitVec.ofNat 64) h).trans (empty64 seed).symm)

theorem hash64_0 (seed : Word.U64) :
    ∃ a b, Read 7 a ∧ Read 8 b ∧
      Returns (scalarBody a b) [seed] memory (XXH3_64bits_withSeed [] seed) := by
  refine ⟨_, _, word7, word8, ?_⟩
  rw [← combineWords_spec]
  exact prove 64 (unary _ seed memory rfl rfl) (by decide) rfl rfl rfl

end Anneal.XXH3.Empty
end
