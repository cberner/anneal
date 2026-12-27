-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Redb.Retained
public import Anneal.MirWp.Reflection
public import Anneal.InitLemmas

@[expose] public section

namespace Anneal.Redb.Retained

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp

/-!
Arithmetic bridge for the mapper and its caller in
src/tree_store/btree_base.rs:1139-1150 at redb
c64caaa41b960e0daa5bb3e06e91f88387c39dda. Each resumption takes a
callback value as input and reaches the next dispatch with the exact
accumulated amount. This establishes the arithmetic transitions and
does not replace the memory, call, or callback correctness proofs.
-/

abbrev scalar (n : Nat) : ScalarVal := ⟨.isize, false, BitVec.ofNat 128 n⟩
abbrev word (n : Nat) : Val := .scalar (scalar n)

private theorem bits {n : Nat} (small : n < limit) :
    (BitVec.ofNat 128 n).toNat = n :=
  bv_toNat_ofNat_of_lt (Nat.lt_trans small (by decide))

private theorem bounded {n : Nat} (small : n < limit) :
    (BitVec.ofNat 128 n).toNat < intWidthModulus .isize := by
  rw [bits small]
  exact small

private theorem increment {i : Nat} (ok : i + 1 < limit) :
    evalBinOp .addWithOverflow (word i) (word 1) =
      .ok (.tuple [word (i + 1), .bool false]) := by
  have small : i < limit := Nat.lt_trans (Nat.lt_succ_self _) ok
  have one : 1 < limit := by decide
  have exactSum : i + 1 < intWidthModulus .isize := ok
  rw [evalBinOp_addWithOverflow_unsigned_eq .isize (bounded small) (bounded one),
    bits small, bits one, nat_mod_eq_of_lt exactSum, decide_eq_false (Nat.not_le_of_lt exactSum)]

private theorem subtract {left right result : Nat}
    (ok : left < limit) (sum : left = result + right) :
    evalBinOp .subWithOverflow (word left) (word right) =
      .ok (.tuple [word result, .bool false]) := by
  have le : right ≤ left := by rw [sum]; exact Nat.le_add_left _ _
  have small : right < intWidthModulus .isize := Nat.lt_of_le_of_lt le ok
  have diff : result < intWidthModulus .isize := by
    rw [sum] at ok
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) ok
  rw [evalBinOp_subWithOverflow_unsigned_eq .isize (bounded ok) (bounded small),
    bits ok, bits small, decide_eq_false (Nat.not_lt_of_ge le), sum, Nat.add_assoc,
    Nat.add_sub_of_le (Nat.le_of_lt small), nat_add_mod_self_right, nat_mod_eq_of_lt diff]

private theorem checked_sum {n : Nat} (ok : n < limit) :
    truncateScalarWithHostOverflow .isize false (Int.ofNat n) = .ok (scalar n, false) := by
  have small : n < intWidthModulus .isize := ok
  have exactBits : truncateBits .isize (bvOfInt 128 (Int.ofNat n)) = BitVec.ofNat 128 n := by
    apply bitVec_eq_of_toNat_eq
    rw [truncateBits_bvOfInt_ofNat_toNat, nat_mod_eq_of_lt small, bits ok]
  have fits : ¬ (Int.ofNat n < 0 ∨ Int.ofNat n ≥ Int.ofNat (intWidthModulus .isize)) := by
    intro bad
    cases bad with
    | inl neg => exact Nat.not_lt_zero _ ((int_ofNat_lt_iff n 0).1 neg)
    | inr ge => exact Nat.not_le_of_lt small ((int_ofNat_le_iff _ _).1 ge)
  unfold truncateScalarWithHostOverflow
  rw [truncateScalar_unsigned_eq]
  change Except.ok (ScalarVal.mk .isize false (truncateBits .isize (bvOfInt 128 (Int.ofNat n))),
    (decide (Int.ofNat n < 0) || decide (Int.ofNat n ≥ HPow.hPow (2 : Int) 128)) ||
      (truncateBits .isize (bvOfInt 128 (Int.ofNat n)) != bvOfInt 128 (Int.ofNat n))) = _
  rw [unsigned_overflow_flag_eq, decide_eq_false fits, exactBits]

/-- Returning the measured amount advances exactly one position. The
same cursor, borrow tags, stack slot and continuation are passed on,
irrespective of whether the next dispatch finishes or calls again. -/
def Resumes (acc amount : Nat) : Prop :=
  ∀ (tm : TbProgramMeta) (p : Program) (b : Body) (caller : FrameTb)
    (rest : List FrameTb) (st : StateTb) (callee : DefId) (cb : Body)
    (dst : Place) (dstTy : MirTy) (target : BasicBlockId) (uw : UnwindAction)
    (ty : MirTy) (cursor : Val) (tags : TbTagVal) (slot : MemPlace) (index : Nat),
    resumeMappedSumTb tm p b caller rest st callee cb dst dstTy target uw
        (.borrowedMap ty cursor tags slot index acc) (scalar amount) =
      tbContinueStep (advanceBorrowedMapTb tm p b caller rest st callee cb
        dst dstTy target ty cursor tags slot (index + 1) (acc + amount))

theorem resumes {acc amount : Nat} (ok : acc + amount < limit) : Resumes acc amount := by
  intro tm p b caller rest st callee cb dst dstTy target uw ty cursor tags slot index
  have small : amount < limit := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) ok
  have check : checkValV2 (word amount) (.int .isize false) = true :=
    checkVal_scalar_of_toNat_lt (bounded small)
  unfold resumeMappedSumTb
  dsimp only [word, scalar] at check
  dsimp only [word, scalar]
  rw [check, bits small, checked_sum ok]
  dsimp only [scalar]
  rw [Bool.and_false, bits ok]
  rfl

abbrev indexSlice : MirTy := .ref .shared (.slice (.int .isize false))

abbrev iteratorTy (id : Nat) : MirTy :=
  .struct_ ⟨id, 16, 3, [0]⟩ [indexSlice]

abbrev mapperTy (id : Nat) (env : MirTy) : MirTy :=
  .struct_ ⟨id, 24, 3, [0, 16]⟩ [indexSlice, env]

/-- The Map constructor stores the two independent loans without
loading the slice, allocating a mapper slot, or invoking the callback. -/
theorem map (tm : TbTypeMeta) (dst : LocalId) (facts : MiriTypeFacts)
    (st : StateTb) (vts : List VTableDesc) (it id : Nat) (env : MirTy)
    (view mapper : Val) (parent captured : TbTagVal)
    (iterOk : isSliceIteratorState (iteratorTy it) = true)
    (mapOk : isIndexMapTb (mapperTy id env) = true)
    (valid : checkValV2 mapper env = true) :
    execCoreCallTb tm dst facts st .sliceMap
        [(iteratorTy it, .tuple [view]), (env, mapper)] [.seq [parent], captured]
        (mapperTy id env) vts =
      (.ok (.tuple [view, mapper]) st.mem, .seq [parent, captured], st) := by
  change (if ((isSliceIteratorState (iteratorTy it) && isIndexMapTb (mapperTy id env)) ||
      (isBufferCursorTb (iteratorTy it) && isBufferCursorTb (mapperTy id env)) ||
      (isBoundCursorV2 (iteratorTy it) && isBoundCursorV2 (mapperTy id env)) ||
      (isSharedRecordCursor (iteratorTy it) && isChildMapV2 (mapperTy id env))) &&
      MirTy.beq indexSlice indexSlice && MirTy.beq env env && checkValV2 mapper env then
      (CoreCallOutcome.ok (.tuple [view, mapper]) st.mem, TbTagVal.seq [parent, captured], st)
    else (.fault .unsupported, .none, st)) = _
  rw [iterOk, mapOk, mirTy_beq_refl, mirTy_beq_refl, valid]
  rfl

/-- One mapper call and one successful sum transition per element of
the removal slice, in order. The value of the last accumulated word is
the result, even on an empty slice. -/
inductive Visits (f : Nat → Option Nat) : Nat → List Nat → Nat → Prop where
  | done (acc) : Visits f acc [] acc
  | visit {acc i amount ids total}
      (exclusive : evalBinOp .addWithOverflow (word i) (word 1) =
        .ok (.tuple [word (i + 1), .bool false]))
      (mapped : f i = some amount) (resume : Resumes acc amount)
      (tail : Visits f (acc + amount) ids total) :
      Visits f acc (i :: ids) total

private theorem visits {f : Nat → Option Nat} {ids : List Nat} {acc total : Nat}
    (run : removedBytes f ids acc = some total) : Visits f acc ids total := by
  induction ids generalizing acc with
  | nil => cases run; exact .done _
  | cons i ids ih =>
    rw [removedBytes] at run
    cases (inferInstance : Decidable (i + 1 < limit)) with
    | isTrue index =>
      rw [ite_eq_left index] at run
      cases read : f i with
      | none => rw [read] at run; cases run
      | some amount =>
        rw [read] at run
        dsimp only at run
        cases (inferInstance : Decidable (acc + amount < limit)) with
        | isTrue ok =>
          rw [ite_eq_left ok] at run
          exact .visit (increment index) read (resumes ok) (ih run)
        | isFalse bad => rw [ite_eq_right bad] at run; cases run
    | isFalse bad => rw [ite_eq_right bad] at run; cases run

/-- The fixed- and variable-width cases use identical index and sum
arithmetic. Neither final subtraction wraps or raises an assertion. -/
theorem Erases.checked {fmt : Layout} {raw : Bytes} {xs kept : List Entry}
    {ids : List Nat} {cut : Nat} (edit : Erases 0 xs ids kept cut)
    (decoded : decodePage fmt raw = some (.leaf xs))
    (fit : LeafFits fmt raw xs) (size : raw.length < limit) :
    Visits (fun i => lengthOfPairs fmt raw xs.length i (i + 1)) 0 ids cut ∧
    evalBinOp .subWithOverflow (word xs.length) (word ids.length) =
      .ok (.tuple [word kept.length, .bool false]) ∧
    evalBinOp .subWithOverflow (word (payloadBytes xs)) (word cut) =
      .ok (.tuple [word (payloadBytes kept), .bool false]) := by
  have enough : payloadBytes xs < limit :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) fit.2.2.2) size
  have count : xs.length < limit := Nat.lt_of_le_of_lt fit.2.1 (by decide)
  have sum := edit.fold (acc := 0) (measurements decoded fit).1
    (by rw [Nat.zero_add]; exact count)
    (by rw [Nat.zero_add]; exact Nat.lt_of_le_of_lt edit.summary.2.1 enough)
  rw [Nat.zero_add] at sum
  exact ⟨visits sum, subtract count edit.count, subtract enough edit.bytes⟩

end Anneal.Redb.Retained
