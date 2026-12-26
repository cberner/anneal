-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SharedArith
import SharedFrame
import ReadMir
import Spec
import PageInputSpec

namespace SharedWord
open SharedHeap Trusted.MirAst Trusted.MirSemantics
open TbTrace SharedUse Spec Anneal.MirWp Anneal.InitLemmas

variable {m n i : Nat} {s : StateTb} {tv tv' : TbTagVal} {tys : List MirTy}
  {ls : Slots} {ts : TbTrace.Tags} {a b : Operand}

theorem option_ok (small : m < 18446744073709551616) :
    checkValV2 (.optionVal (some (word m))) opt = true :=
  SharedArith.word_ok small

-- Constructing `Some` wraps the payload tag, even for an untagged word.
theorem aggregateOption (small : m < 18446744073709551616)
    (read : evalOperandToSlotTb tys ls ts s a =
      .ok (usize, some (word m), tv, ls₁, ts₁, s₁)) :
    evalRvalueTb {} (some i) tys ls ts s opt
        (.aggregateOption 1 usize (some a)) [] =
      .ok (.optionVal (some (word m)), .some tv, ls₁, ts₁, s₁) := by
  simp only [evalRvalueTb, read, SharedArith.word_ok small]
  rfl

-- Both a constructed `Some` and the result of `checked_sub` pass through
-- `Try::branch`. The call drops the tag. The destination checks the bound.
theorem tryBranchOption :
    execCoreCallTb {} i {} s (.tryBranchOption usize)
        [(opt, .optionVal (some (word m)))] [tv] ReadMir.ty_20 [] =
      (.ok (.adtVal 0 (.tuple [word m])) s.mem, .none, s) := rfl

theorem branch_ok (small : m < 18446744073709551616) :
    checkValV2 (.adtVal 0 (.tuple [word m])) ReadMir.ty_20 = true := by
  change (checkValV2 (word m) usize && true) = true
  rw [SharedArith.word_ok small]
  rfl

theorem checkedSubOne (small : m < 18446744073709551616) (pos : 0 < m) :
    execCoreCallTb {} i {} s (.numCheckedSub .isize false)
        [(usize, word m), (usize, word 1)] [tv, .none] opt [] =
      (.ok (.optionVal (some (word (m - 1)))) s.mem, .none, s) := by
  -- The `checked_sub` contract and MIR `SubWithOverflow` compute the same
  -- scalar and overflow flag. Reuse the MIR proof for the `Some` arm.
  have sub := SharedArith.sub (n := 1) small (by decide) pos
  let diff := decodeScalar ⟨.isize, false, BitVec.ofNat 128 m⟩ - Int.ofNat 1
  let bits := bvOfInt 128 diff
  let value := Val.scalar ⟨.isize, false, truncateBits .isize bits⟩
  let overflow :=
    intHostOverflow false diff || (truncateBits .isize bits != bits)
  change (if overflow && false then Except.error FaultKind.undefined
    else Except.ok (Val.tuple [value, .bool overflow])) = _ at sub
  rw [Bool.and_false, ite_bool_false (b := false) rfl] at sub
  let ⟨payload, tail⟩ := List.cons.inj (Val.tuple.inj (Except.ok.inj sub))
  have clean := Val.bool.inj (List.cons.inj tail).1
  have result : execCoreCallOpWithVTablesOutcome [] s.mem
      (.numCheckedSub .isize false) [(usize, word m), (usize, word 1)] opt =
      .ok (.optionVal (some (word (m - 1)))) s.mem := by
    change CoreCallOutcome.ofExcept
      (if overflow then .ok (.optionVal none, s.mem)
       else .ok (.optionVal (some value), s.mem)) = _
    rw [clean, payload]
    rfl
  dsimp only [execCoreCallTb]
  rw [result]
  rfl

private theorem bits_nat (small : m < 18446744073709551616) :
    (BitVec.ofNat 128 m).toNat = m :=
  bv_toNat_ofNat_of_lt
    (Nat.lt_of_lt_of_le small (intWidthModulus_le_pow_128 .isize))

-- Evaluate the second operand with the locals and tags left by the first.
-- Constructing the range requires no ordering between its endpoints.
theorem aggregateRange (hm : m < 18446744073709551616)
    (hn : n < 18446744073709551616)
    (start : evalOperandToSlotTb tys ls ts s a =
      .ok (usize, some (word m), tv, ls₁, ts₁, s₁))
    (stop : evalOperandToSlotTb tys ls₁ ts₁ s₁ b =
      .ok (usize, some (word n), tv', ls₂, ts₂, s₂)) :
    evalRvalueTb {} (some i) tys ls ts s (.range usize)
        (.aggregateRange usize a b) [] =
      .ok (.range (UInt64.ofNat m) (UInt64.ofNat n), .none, ls₂, ts₂, s₂) := by
  simp only [evalRvalueTb, start, stop, word, bits_nat hm, bits_nat hn]
  rfl

theorem range_ok :
    checkValV2 (.range (UInt64.ofNat m) (UInt64.ofNat n)) (.range usize) =
      true := rfl

end SharedWord
