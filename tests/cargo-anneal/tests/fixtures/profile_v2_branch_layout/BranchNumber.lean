-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BranchMir
import SharedArray
import SharedReturn
import Decode
import Anneal.MirSymExec.V2.Program.Conversion
import Anneal.NatBitwise

namespace BranchNumber
open SharedHeap Trusted.MirAst Trusted.MirSemantics
open BranchMir TbTrace SharedFrame
open Anneal.MirWp Anneal.MirSymExec.V2.ProgramExec Anneal.NatBitwise

-- The same word supplies the eight bytes copied by the caller and the
-- scalar reconstructed by u64::from_le_bytes.
abbrev word (p : Spec.Page) : Nat :=
  p.index + 1048576 * p.region + 576460752303423488 * p.order

variable {p : Spec.Page}

private theorem index_lt (ok : p.valid) : p.index < 1048576 :=
  Nat.lt_of_succ_le (Nat.le_trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2))) ok.2.2)

theorem word_lt (ok : p.valid) : word p < 256 ^ 8 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add
    (Nat.add_le_add (Nat.le_of_lt (index_lt ok))
      (Nat.mul_le_mul_left 1048576 (Nat.le_of_lt ok.1)))
    (Nat.mul_le_mul_left 576460752303423488 ok.2.1)) (by decide)

private theorem order_lt (ok : p.valid) : p.order < 64 :=
  Nat.lt_of_le_of_lt ok.2.1 (by decide)

private theorem orderFits (ok : p.valid) : p.order < intWidthModulus .i8 :=
  Nat.lt_trans (order_lt ok) (by decide)

private theorem indexFits (ok : p.valid) : p.index < intWidthModulus .i32 :=
  Nat.lt_trans (index_lt ok) (by decide)

theorem plain (ok : p.valid) : SharedReturn.Plain ty_7 (Spec.pageVal p) := by
  refine ⟨?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ => rfl⟩
  exact Bool.and_eq_true_iff.mpr
    ⟨SharedArray.int_ok .i32 (Nat.lt_trans ok.1 (by decide)),
      Bool.and_eq_true_iff.mpr
        ⟨SharedArray.int_ok .i32 (indexFits ok),
          Bool.and_eq_true_iff.mpr
            ⟨SharedArray.int_ok .i8 (orderFits ok), rfl⟩⟩⟩

-- Decode.page already proves that valid indices fit the shortened field
-- for their order. Read off the three equalities used by the MIR shifts.
private theorem fields (ok : p.valid) :
    word p / 576460752303423488 = p.order ∧
    word p % (2 ^ (20 - p.order)) = p.index ∧
    word p / 1048576 % 1048576 = p.region := by
  have decoded := Decode.page ok []
  unfold Spec.readNumber Spec.Page.encode at decoded
  rw [Decode.number (word_lt ok)] at decoded
  have order : word p / 576460752303423488 = p.order :=
    congrArg Spec.Page.order decoded
  refine ⟨order, ?_, congrArg Spec.Page.region decoded⟩
  rw [← order]
  exact congrArg Spec.Page.index decoded

private abbrev uint (w : IntWidth) (n : Nat) : Val :=
  unsigned w (BitVec.ofNat 128 n)

private theorem bits {n : Nat} (h : n < intWidthModulus .i64) :
    (BitVec.ofNat 128 n).toNat = n :=
  toNat_bvOfNat_128 (Nat.lt_trans h (by decide))

private theorem fits {n : Nat} {w : IntWidth} (h : n < intWidthModulus w) :
    (BitVec.ofNat 128 n).toNat < intWidthModulus w :=
  Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

private theorem shrConstant {n : Nat} {y : BitVec 128}
    (h : n < intWidthModulus .i64) (hy : y.toNat < intWidthHalfModulus .i32) :
    evalBinOp .shr (uint .i64 n) (.scalar ⟨.i32, true, y⟩) =
      .ok (uint .i64 (n / 2 ^ (y.toNat % 64))) := by
  have step := evalBinOp_shr_unsigned_signed_rhs_eq .i64 .i32 (fits h) hy
  rw [bits h] at step
  rw [← Nat.shiftRight_eq_div_pow]
  exact step

private theorem rightMask (k : Nat) :
    Nat.shiftRight 1048575 k = Nat.pow 2 (20 - k) - 1 := by
  apply eq_of_testBit_eq
  intro i
  rw [testBit_shiftRight, testBit_two_pow_sub_one]
  have h := testBit_two_pow_sub_one 20 (i + k)
  rw [show Nat.testBit 1048575 (i + k) = decide (i + k < 20) from h]
  cases Nat.lt_or_ge (i + k) 20 with
  | inl a =>
    rw [decide_eq_true a, decide_eq_true (Nat.lt_sub_iff_add_lt.mpr a)]
  | inr a =>
    rw [decide_eq_false (Nat.not_lt_of_ge a),
      decide_eq_false (fun e => Nat.not_lt_of_ge a
        (Nat.lt_sub_iff_add_lt.mp e))]

private theorem shiftAllowed (ok : p.valid) :
    evalBinOp .lt (uint .i8 p.order) (uint .i8 64) = .ok (.bool true) := by
  have h := orderFits ok
  have step := lt_unsigned (fits h) (fits (n := 64) (by decide))
  rw [bits (Nat.lt_trans h (by decide)), bits (n := 64) (by decide),
    decide_eq_true (order_lt ok)] at step
  exact step

private theorem shrByte (ok : p.valid) :
    evalBinOp .shr (uint .i64 1048575) (uint .i8 p.order) =
      .ok (uint .i64 (Nat.pow 2 (20 - p.order) - 1)) := by
  have h := orderFits ok
  have step := evalBinOp_shr_unsigned_eq .i64 .i8
    (fits (n := 1048575) (by decide)) (fits h)
  rw [bits (n := 1048575) (by decide), bits (Nat.lt_trans h (by decide)),
    show IntWidth.i64.bitWidth = 64 from rfl,
    Anneal.InitLemmas.nat_mod_eq_of_lt (order_lt ok), rightMask] at step
  exact step

private theorem mask_lt {k : Nat} (width : k ≤ 20) :
    Nat.pow 2 k - 1 < intWidthModulus .i64 :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _)
    (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) width)
      (by decide))

private theorem mask {n k m : Nat} (h : n < intWidthModulus .i64)
    (width : k ≤ 20) (eq : n % (2 ^ k) = m) :
    evalBinOp .bitAnd (uint .i64 n) (uint .i64 (Nat.pow 2 k - 1)) =
      .ok (uint .i64 m) := by
  have step := evalBinOp_bitAnd_eq .i64 false _ _ (fits h)
    (fits (mask_lt width))
  have small : m < intWidthModulus .i64 := by
    rw [← eq]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h
  change Nat.mod n (Nat.pow 2 k) = m at eq
  rw [bits h, bits (mask_lt width), land_two_pow_sub_one_eq_mod, eq,
    truncateBits_ofNat_of_lt .i64 small] at step
  exact step

private theorem orderShift (ok : p.valid) :
    evalBinOp .shr (uint .i64 (word p))
      (.scalar ⟨.i32, true, BitVec.ofNat 128 59⟩) =
      .ok (uint .i64 p.order) := by
  rw [← (fields ok).1]
  exact shrConstant (y := BitVec.ofNat 128 59) (word_lt ok) (by decide)

private theorem regionShift (ok : p.valid) :
    evalBinOp .shr (uint .i64 (word p))
      (.scalar ⟨.i32, true, BitVec.ofNat 128 20⟩) =
      .ok (uint .i64 (word p / 1048576)) :=
  shrConstant (y := BitVec.ofNat 128 20) (word_lt ok) (by decide)

-- Normalize the mask before matching the MIR literal. Reducing the whole
-- bitwise operation during unification exceeds the heartbeat budget.
private theorem regionMask (ok : p.valid) :
    evalBinOp .bitAnd (uint .i64 (word p / 1048576)) (uint .i64 1048575) =
      .ok (uint .i64 p.region) := by
  have h : word p / 1048576 < intWidthModulus .i64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (word_lt ok)
  have rem : word p / 1048576 % (2 ^ 20) = p.region := (fields ok).2.2
  have step := mask h (Nat.le_refl 20) rem
  rw [show Nat.pow 2 20 - 1 = 1048575 from rfl] at step
  exact step

variable {s : StateTb} {x : Loans} {tys : List MirTy} {ls : Slots}
  {ts : TbTrace.Tags} {dst : Nat} {a b : Operand}

-- These scalar operations consume local operands without touching loans.
private theorem binary {op : BinOp} {ty : MirTy} {l r : ScalarVal} {v : Val}
    (lhs : evalPrimitiveOperandTb tys ls ts s a =
      .ok (.scalar l, ls₁, ts₁, s))
    (rhs : evalPrimitiveOperandTb tys ls₁ ts₁ s b =
      .ok (.scalar r, ls₂, ts₂, s))
    (result : evalBinOp op (.scalar l) (.scalar r) = .ok v) :
    evalRvalueTb {} (some dst) tys ls ts s ty (.binaryOp op a b) [] =
      .ok (v, .none, ls₂, ts₂, s) := by
  rw [evalRvalueTb]
  · simp only [lhs, rhs, result]
  · intro h
    subst op
    dsimp only [evalBinOp] at result
    cases same : IntWidth.beq l.width r.width && (l.signed == r.signed) <;>
      rw [same] at result <;> cases result

private theorem cast {n : Nat} {w : IntWidth}
    (h : n < intWidthModulus .i64) (small : n < intWidthModulus w)
    (read : evalOperandToSlotTb tys ls ts s a =
      .ok (.int .i64 false, some (uint .i64 n), .none, ls₁, ts₁, s)) :
    evalRvalueTb {} (some dst) tys ls ts s (.int w false)
      (.cast .intToInt a (.int w false)) [] =
      .ok (uint w n, .none, ls₁, ts₁, s) := by
  have same : MirTy.beq (.int w false) (.int w false) = true := by
    cases w <;> rfl
  dsimp only [evalRvalueTb]
  rw [read]
  dsimp only [uint, unsigned]
  rw [same, evalIntToIntCast_unsigned, bits h,
    Anneal.InitLemmas.nat_mod_eq_of_lt h,
    Anneal.InitLemmas.nat_mod_eq_of_lt small]
  rfl

private abbrev pageArgs (p : Spec.Page) : List (MirTy × Val) :=
  [(.int .i32 false, uint .i32 p.region), (.int .i32 false, uint .i32 p.index),
    (.int .i8 false, uint .i8 p.order)]

private theorem aggregate {ops : List Operand}
    (ok : p.valid)
    (read : evalArgOperandsTb tys ls ts s ops =
      .ok (pageArgs p, [.none, .none, .none], ls₁, ts₁, s)) :
    evalRvalueTb {} (some dst) tys ls ts s ty_7 (.aggregateStruct ty_7 ops) [] =
      .ok (Spec.pageVal p, .seq [.none, .none, .none], ls₁, ts₁, s) := by
  have valid : checkValV2List (argValues (pageArgs p))
      [.int .i32 false, .int .i32 false, .int .i8 false] = true :=
    (plain ok).typed
  simp only [evalRvalueTb, read, valid]
  rfl

private abbrev success (n : Nat) := Val.adtVal 0 (.tuple [uint .i32 n])

private theorem tryIndex (s : StateTb) (ok : p.valid) :
    execCoreCallTb {} 10 {} s (.intTryFrom .i64 false .i32 false)
      [(.int .i64 false, uint .i64 p.index)] [.none] ty_30 [] =
      (.ok (success p.index) s.mem, .none, s) := by
  have small := indexFits ok
  have h : p.index < intWidthModulus .i64 := Nat.lt_trans small (by decide)
  have convert : execCoreCallOpWithMemOutcome s.mem
      (.intTryFrom .i64 false .i32 false)
      [(.int .i64 false, uint .i64 p.index)] ty_30 =
      .ok (success p.index) s.mem := by
    unfold ty_30 ty_28 ty_29 ty_27 ty_26
    rw [try_unsigned (fits h) rfl ?_ ?_ (decide_eq_true (fits small))]
    · change CoreCallOutcome.ok (.adtVal 0
        (.tuple [scalarResult .i32 (BitVec.ofNat 128 p.index).toNat])) _ = _
      rw [bits h, scalarResult, Nat.mod_eq_of_lt small]
      rfl
    · rfl
    · rfl
  dsimp only [execCoreCallTb, execCoreCallOpWithVTablesOutcome]
  rw [convert]
  rfl

private theorem unwrapIndex (s : StateTb) (ok : p.valid) :
    execCoreCallTb {} 9 {} s (.resultUnwrap (.int .i32 false) ty_27)
      [(ty_30, success p.index)] [.none] (.int .i32 false) [] =
      (.ok (uint .i32 p.index) s.mem, .none, s) := by
  have typed : checkValV2 (uint .i32 p.index) (.int .i32 false) = true :=
    SharedArray.int_ok .i32 (indexFits ok)
  dsimp only [execCoreCallTb, execCoreCallOpWithVTablesOutcome,
    execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
    execAllocCoreCallInfallible, execCoreCallWithMemOutcome,
    execCoreContractOpOutcome, ty_30, success]
  simp only [adtResultShapeV2, typed]
  rfl

private abbrev empty := LocalSlot.immediate none

-- The first nine locals retain the bytes, the decoded word and its order.
-- Slots 7, 8, 15, 20 and 21 are live even outside their shift checks.
private abbrev decoded (p : Spec.Page) : Slots :=
  [empty, slot (Spec.arrayVal p.encode), slot (uint .i64 (word p)), .dead,
    slot (uint .i8 p.order), .dead, .dead, empty, empty]

private abbrev tailSlots : Slots :=
  [empty] ++ List.replicate 4 .dead ++ [empty, empty] ++ List.replicate 3 .dead

private abbrev tags : TbTrace.Tags := List.replicate 25 .none

private abbrev afterOrder (p : Spec.Page) : Slots :=
  decoded p ++ [empty, empty, empty, slot (uint .i64 (word p)), empty,
    slot (uint .i8 p.order)] ++ tailSlots

private abbrev afterIndex (p : Spec.Page) : Slots :=
  decoded p ++ [slot (uint .i32 p.index), empty] ++
    List.replicate 4 .dead ++ tailSlots

variable {root : Nat} {stack : Stack} {post : TerminalOut → Prop}

-- Blocks 5 and 6 extract the region and assemble the three fields.
private theorem finish (valid : Valid s.mem x) (ok : p.valid)
    (next : Resume (entryProgForBody program root) tbProgramMeta post
      s stack x 8 body_8 (Spec.pageVal p) (.seq [.none, .none, .none])) :
    Runs (entryProgForBody program root) tbProgramMeta post
      (atFrame s stack x 8 5 0 (afterIndex p) tags) := by
  have region : p.region < intWidthModulus .i32 := Nat.lt_trans ok.1 (by decide)
  have wide : p.region < intWidthModulus .i64 := Nat.lt_trans region (by decide)
  have typed := SharedArray.int_ok .i32 region
  have h : word p / 1048576 < intWidthModulus .i64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (word_lt ok)
  refine steps 5 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump]
  refine TbTrace.assign rfl rfl rfl rfl rfl rfl
    (SharedArray.int_ok .i64 (word_lt ok)) rfl rfl ?_
  refine steps 3 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (regionShift ok)) (SharedArray.int_ok .i64 h) rfl rfl ?_
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (regionMask ok))
    (SharedArray.int_ok .i64 wide) rfl rfl ?_
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (cast wide region rfl) typed rfl rfl ?_
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump]
  refine TbTrace.assign rfl rfl rfl rfl rfl rfl typed rfl rfl ?_
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl rfl
    (SharedArray.int_ok .i32 (indexFits ok)) rfl rfl ?_
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl rfl
    (SharedArray.int_ok .i8 (orderFits ok)) rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (aggregate ok rfl)
    (plain ok).typed rfl rfl ?_
  refine steps 7 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump]
  exact next x valid (.refl _) 6 20 _ _ _ rfl rfl rfl rfl rfl rfl
    (fun _ => rfl)

-- Blocks 3 and 4 narrow the masked index through TryFrom and unwrap.
private theorem index (valid : Valid s.mem x) (ok : p.valid)
    (next : Resume (entryProgForBody program root) tbProgramMeta post
      s stack x 8 body_8 (Spec.pageVal p) (.seq [.none, .none, .none])) :
    Runs (entryProgForBody program root) tbProgramMeta post
      (atFrame s stack x 8 3 0 (afterOrder p) tags) := by
  have width := Nat.sub_le 20 p.order
  have small := indexFits ok
  have typed := SharedArray.int_ok .i32 small
  have result : checkValV2 (success p.index) ty_30 = true :=
    Bool.and_eq_true_iff.mpr ⟨typed, rfl⟩
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (shrByte ok))
    (SharedArray.int_ok .i64 (mask_lt width)) rfl rfl ?_
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mask (word_lt ok) width (fields ok).2.1))
    (SharedArray.int_ok .i64 (Nat.lt_trans small (by decide))) rfl rfl ?_
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump]
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (tryIndex _ ok) rfl result rfl ?_
  refine steps 1 rfl ?_
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (unwrapIndex _ ok) rfl typed rfl ?_
  exact finish valid ok next

-- The decoder reaches the return instruction with the original loans.
-- Each scalar field contributes an empty tag to the aggregate.
theorem run (root : Nat) (valid : Valid s.mem x)
    {p : Spec.Page} (ok : p.valid) :
    Executes (entryProgForBody program root) tbProgramMeta s x 8 body_8
      [Spec.arrayVal p.encode] [.none] (Spec.pageVal p)
      (.seq [.none, .none, .none]) := by
  intro stack post next
  have small := word_lt ok
  have typed := SharedArray.int_ok .i64 small
  have order := orderFits ok
  have wide : p.order < intWidthModulus .i64 := Nat.lt_trans order (by decide)
  have byte := SharedArray.int_ok .i8 order
  refine steps 2 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl rfl
    (SharedArray.array_ok 8 (word p)) rfl rfl ?_
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (SharedArray.intFromLeBytes _ _ .i64 small) rfl typed rfl ?_
  refine steps 4 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump]
  refine TbTrace.assign rfl rfl rfl rfl rfl rfl typed rfl rfl ?_
  refine steps 3 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (binary rfl rfl (orderShift ok))
    (SharedArray.int_ok .i64 wide) rfl rfl ?_
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (cast wide order rfl) byte rfl rfl ?_
  refine steps 5 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump]
  refine TbTrace.assign rfl rfl rfl rfl rfl rfl typed rfl rfl ?_
  refine steps 2 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl rfl byte rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (shiftAllowed ok)) rfl rfl rfl ?_
  refine steps 1 rfl ?_
  exact index valid ok next

end BranchNumber
