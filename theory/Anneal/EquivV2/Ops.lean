-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.SimpLemmas
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.AutoV2.Ints
public import Anneal.EquivV2.Beq
public import Anneal.EquivV2.Effect

public section

/-!
# Equality of effects (`Anneal.EquivV2.Ops`)

`opCode` numbers the core operations that a comparison supports. It returns
nothing for any other operation, so a new one is rejected until it gets a
number here.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- A core operation as a number with its arguments. -/
inductive OpCode where
  | plain (n : Nat)
  | int (n : Nat) (w : IntWidth) (s : Bool)
  | ty (n : Nat) (t : MirTy)
  | tys (n : Nat) (t u : MirTy)
  | sized (n : Nat) (t : MirTy) (len : Nat)
  | ptr (n : Nat) (mu : Mutability) (t : MirTy)
  | cmp (w : IntWidth) (s b : Bool)
  | conv (n : Nat) (w : IntWidth) (s : Bool) (w' : IntWidth) (s' : Bool)

/-- The number of a core operation. -/
@[expose] def opCode : CoreCallOp → Option OpCode
  | .sliceLen => some (.plain 0)
  | .sliceGetUncheckedRangeTo => some (.plain 1)
  | .sliceGetUncheckedRangeFrom => some (.plain 2)
  | .sliceGetUncheckedRange => some (.plain 3)
  | .sliceGetUncheckedIndex => some (.plain 4)
  | .sliceIter => some (.plain 5)
  | .sliceIntoIter => some (.plain 6)
  | .sliceEnumerate => some (.plain 7)
  | .sliceZip => some (.plain 8)
  | .sliceChunksExact => some (.plain 9)
  | .sliceNext => some (.plain 10)
  | .rangeInclusiveNew => some (.plain 11)
  | .rangeRev => some (.plain 12)
  | .rangeIntoIter => some (.plain 13)
  | .rangeNext => some (.plain 14)
  | .vecLen => some (.plain 15)
  | .vecPush => some (.plain 16)
  | .vecResize => some (.plain 17)
  | .vecExtendFromSlice => some (.plain 18)
  | .vecIndex => some (.plain 19)
  | .vecIndexMut => some (.plain 20)
  | .vecDeref => some (.plain 21)
  | .vecDerefMut => some (.plain 22)
  | .vecReserve => some (.plain 23)
  | .boxFromVec => some (.plain 24)
  | .boxDeref => some (.plain 25)
  | .boxDerefMut => some (.plain 26)
  | .boxClone => some (.plain 27)
  | .strAsBytes => some (.plain 28)
  | .usizeUncheckedSub => some (.plain 29)
  | .vec .isEmpty => some (.plain 30)
  | .vec .clear => some (.plain 31)
  | .vec .truncate => some (.plain 32)
  | .vec .pop => some (.plain 33)
  | .vec .insert => some (.plain 34)
  | .vec .remove => some (.plain 35)
  | .vec .swapRemove => some (.plain 36)
  | .vec .extendVec => some (.plain 37)
  | .vec (.indexRange .shared) => some (.plain 38)
  | .vec (.indexRange .mut) => some (.plain 39)
  | .vec .pushDrop => some (.plain 40)
  | .numIsMultipleOf w s => some (.int 0 w s)
  | .numNextMultipleOf w s => some (.int 1 w s)
  | .numDivCeil w s => some (.int 2 w s)
  | .numCheckedAdd w s => some (.int 3 w s)
  | .numCheckedMul w s => some (.int 4 w s)
  | .numCheckedSub w s => some (.int 5 w s)
  | .numCheckedShl w s => some (.int 6 w s)
  | .numSaturatingAdd w s => some (.int 7 w s)
  | .numSaturatingSub w s => some (.int 8 w s)
  | .numSaturatingMul w s => some (.int 9 w s)
  | .numWrappingShl w s => some (.int 10 w s)
  | .numWrappingShr w s => some (.int 11 w s)
  | .numRotateLeft w s => some (.int 12 w s)
  | .numRotateRight w s => some (.int 13 w s)
  | .numLeadingZeros w s => some (.int 14 w s)
  | .numCountOnes w s => some (.int 15 w s)
  | .numTrailingZeros w s => some (.int 16 w s)
  | .numCountZeros w s => some (.int 17 w s)
  | .numSwapBytes w s => some (.int 18 w s)
  | .numReverseBits w s => some (.int 19 w s)
  | .numToLe w s => some (.int 20 w s)
  | .numFromLe w s => some (.int 21 w s)
  | .numToBe w s => some (.int 22 w s)
  | .numFromBe w s => some (.int 23 w s)
  | .numNextPowerOfTwo w s => some (.int 24 w s)
  | .numIsPowerOfTwo w => some (.int 25 w false)
  | .numOverflowingAdd w s => some (.int 26 w s)
  | .numOverflowingSub w s => some (.int 27 w s)
  | .numOverflowingMul w s => some (.int 28 w s)
  | .nonZeroGet w s => some (.int 29 w s)
  | .nonZeroNew w s => some (.int 30 w s)
  | .nonZeroNewUnchecked w s => some (.int 31 w s)
  | .cmpMin w s => some (.int 32 w s)
  | .cmpMax w s => some (.int 33 w s)
  | .cmpClamp w s => some (.int 34 w s)
  | .refIntOrdCmp w s => some (.int 35 w s)
  | .intToLeBytes w s => some (.int 36 w s)
  | .intFromLeBytes w s => some (.int 37 w s)
  | .intToBeBytes w s => some (.int 38 w s)
  | .intFromBeBytes w s => some (.int 39 w s)
  | .intToNeBytes w s => some (.int 40 w s)
  | .intFromNeBytes w s => some (.int 41 w s)
  | .slice (.binarySearch w s) => some (.int 42 w s)
  | .intFrom w s w' s' => some (.conv 0 w s w' s')
  | .intTryFrom w s w' s' => some (.conv 1 w s w' s')
  | .refIntPartialEq w s b => some (.cmp w s b)
  | .sliceLast t => some (.ty 0 t)
  | .sliceGet t => some (.ty 1 t)
  | .sliceCopyFromSlice t => some (.ty 2 t)
  | .sliceIsEmpty t => some (.ty 3 t)
  | .memReplace t => some (.ty 4 t)
  | .memSwap t => some (.ty 5 t)
  | .memSizeOf t => some (.ty 6 t)
  | .optionIsSome t => some (.ty 7 t)
  | .optionIsNone t => some (.ty 8 t)
  | .optionTake t => some (.ty 9 t)
  | .optionUnwrap t => some (.ty 10 t)
  | .tryBranchOption t => some (.ty 11 t)
  | .fromResidualOption t => some (.ty 12 t)
  | .defaultVal t => some (.ty 13 t)
  | .vecNew t => some (.ty 14 t)
  | .vecWithCapacity t => some (.ty 15 t)
  | .boxNew t => some (.ty 16 t)
  | .partialEqNe t => some (.ty 17 t)
  | .scalarClone t => some (.ty 18 t)
  | .slice (.swap t) => some (.ty 19 t)
  | .slice (.reverse t) => some (.ty 20 t)
  | .vec (.fromElem t false false) => some (.ty 21 t)
  | .vec (.fromElem t false true) => some (.ty 22 t)
  | .vec (.fromElem t true false) => some (.ty 23 t)
  | .vec (.fromElem t true true) => some (.ty 24 t)
  | .vec (.fromSlice t false) => some (.ty 25 t)
  | .vec (.fromSlice t true) => some (.ty 26 t)
  | .vec (.memTake t) => some (.ty 27 t)
  | .structural (.clone t false) => some (.ty 28 t)
  | .structural (.clone t true) => some (.ty 29 t)
  | .structural (.eq t false) => some (.ty 30 t)
  | .structural (.eq t true) => some (.ty 31 t)
  | .structural (.cmp t) => some (.ty 32 t)
  | .btreeSet (.new t) => some (.ty 33 t)
  | .btreeSet (.len t) => some (.ty 34 t)
  | .btreeSet (.contains t) => some (.ty 35 t)
  | .btreeSet (.insert t) => some (.ty 36 t)
  | .tryBranchResult t u => some (.tys 0 t u)
  | .fromResidualResult t u => some (.tys 1 t u)
  | .resultIsOk t u => some (.tys 2 t u)
  | .resultIsErr t u => some (.tys 3 t u)
  | .resultUnwrap t u => some (.tys 4 t u)
  | .sliceAsChunksMut t n => some (.sized 0 t n)
  | .arrayEq t n => some (.sized 1 t n)
  | .sliceFirstChunk t n => some (.sized 2 t n)
  | .sliceLastChunk t n => some (.sized 3 t n)
  | .sliceAsChunks t n => some (.sized 4 t n)
  | .arrayRefTryFromSlice t n => some (.sized 5 t n)
  | .arrayTryFromSlice t n => some (.sized 6 t n)
  | .sliceIndexRange mu t => some (.ptr 0 mu t)
  | .sliceIndexRangeFrom mu t => some (.ptr 1 mu t)
  | .sliceIndexRangeTo mu t => some (.ptr 2 mu t)
  | .sliceSplitAt mu t => some (.ptr 3 mu t)
  | _ => none

/-- The core operation without arguments that has a number. -/
@[expose] def plainOf : Nat → Option CoreCallOp
  | 0 => some .sliceLen
  | 1 => some .sliceGetUncheckedRangeTo
  | 2 => some .sliceGetUncheckedRangeFrom
  | 3 => some .sliceGetUncheckedRange
  | 4 => some .sliceGetUncheckedIndex
  | 5 => some .sliceIter
  | 6 => some .sliceIntoIter
  | 7 => some .sliceEnumerate
  | 8 => some .sliceZip
  | 9 => some .sliceChunksExact
  | 10 => some .sliceNext
  | 11 => some .rangeInclusiveNew
  | 12 => some .rangeRev
  | 13 => some .rangeIntoIter
  | 14 => some .rangeNext
  | 15 => some .vecLen
  | 16 => some .vecPush
  | 17 => some .vecResize
  | 18 => some .vecExtendFromSlice
  | 19 => some .vecIndex
  | 20 => some .vecIndexMut
  | 21 => some .vecDeref
  | 22 => some .vecDerefMut
  | 23 => some .vecReserve
  | 24 => some .boxFromVec
  | 25 => some .boxDeref
  | 26 => some .boxDerefMut
  | 27 => some .boxClone
  | 28 => some .strAsBytes
  | 29 => some .usizeUncheckedSub
  | 30 => some (.vec .isEmpty)
  | 31 => some (.vec .clear)
  | 32 => some (.vec .truncate)
  | 33 => some (.vec .pop)
  | 34 => some (.vec .insert)
  | 35 => some (.vec .remove)
  | 36 => some (.vec .swapRemove)
  | 37 => some (.vec .extendVec)
  | 38 => some (.vec (.indexRange .shared))
  | 39 => some (.vec (.indexRange .mut))
  | 40 => some (.vec .pushDrop)
  | _ => none

/-- The core operation on an integer type that has a number. -/
@[expose] def intOf (n : Nat) (w : IntWidth) (s : Bool) : Option CoreCallOp :=
  match n with
  | 0 => some (.numIsMultipleOf w s)
  | 1 => some (.numNextMultipleOf w s)
  | 2 => some (.numDivCeil w s)
  | 3 => some (.numCheckedAdd w s)
  | 4 => some (.numCheckedMul w s)
  | 5 => some (.numCheckedSub w s)
  | 6 => some (.numCheckedShl w s)
  | 7 => some (.numSaturatingAdd w s)
  | 8 => some (.numSaturatingSub w s)
  | 9 => some (.numSaturatingMul w s)
  | 10 => some (.numWrappingShl w s)
  | 11 => some (.numWrappingShr w s)
  | 12 => some (.numRotateLeft w s)
  | 13 => some (.numRotateRight w s)
  | 14 => some (.numLeadingZeros w s)
  | 15 => some (.numCountOnes w s)
  | 16 => some (.numTrailingZeros w s)
  | 17 => some (.numCountZeros w s)
  | 18 => some (.numSwapBytes w s)
  | 19 => some (.numReverseBits w s)
  | 20 => some (.numToLe w s)
  | 21 => some (.numFromLe w s)
  | 22 => some (.numToBe w s)
  | 23 => some (.numFromBe w s)
  | 24 => some (.numNextPowerOfTwo w s)
  | 25 => some (.numIsPowerOfTwo w)
  | 26 => some (.numOverflowingAdd w s)
  | 27 => some (.numOverflowingSub w s)
  | 28 => some (.numOverflowingMul w s)
  | 29 => some (.nonZeroGet w s)
  | 30 => some (.nonZeroNew w s)
  | 31 => some (.nonZeroNewUnchecked w s)
  | 32 => some (.cmpMin w s)
  | 33 => some (.cmpMax w s)
  | 34 => some (.cmpClamp w s)
  | 35 => some (.refIntOrdCmp w s)
  | 36 => some (.intToLeBytes w s)
  | 37 => some (.intFromLeBytes w s)
  | 38 => some (.intToBeBytes w s)
  | 39 => some (.intFromBeBytes w s)
  | 40 => some (.intToNeBytes w s)
  | 41 => some (.intFromNeBytes w s)
  | 42 => some (.slice (.binarySearch w s))
  | _ => none

/-- The core operation on a type that has a number. -/
@[expose] def tyOf (n : Nat) (t : MirTy) : Option CoreCallOp :=
  match n with
  | 0 => some (.sliceLast t)
  | 1 => some (.sliceGet t)
  | 2 => some (.sliceCopyFromSlice t)
  | 3 => some (.sliceIsEmpty t)
  | 4 => some (.memReplace t)
  | 5 => some (.memSwap t)
  | 6 => some (.memSizeOf t)
  | 7 => some (.optionIsSome t)
  | 8 => some (.optionIsNone t)
  | 9 => some (.optionTake t)
  | 10 => some (.optionUnwrap t)
  | 11 => some (.tryBranchOption t)
  | 12 => some (.fromResidualOption t)
  | 13 => some (.defaultVal t)
  | 14 => some (.vecNew t)
  | 15 => some (.vecWithCapacity t)
  | 16 => some (.boxNew t)
  | 17 => some (.partialEqNe t)
  | 18 => some (.scalarClone t)
  | 19 => some (.slice (.swap t))
  | 20 => some (.slice (.reverse t))
  | 21 => some (.vec (.fromElem t false false))
  | 22 => some (.vec (.fromElem t false true))
  | 23 => some (.vec (.fromElem t true false))
  | 24 => some (.vec (.fromElem t true true))
  | 25 => some (.vec (.fromSlice t false))
  | 26 => some (.vec (.fromSlice t true))
  | 27 => some (.vec (.memTake t))
  | 28 => some (.structural (.clone t false))
  | 29 => some (.structural (.clone t true))
  | 30 => some (.structural (.eq t false))
  | 31 => some (.structural (.eq t true))
  | 32 => some (.structural (.cmp t))
  | 33 => some (.btreeSet (.new t))
  | 34 => some (.btreeSet (.len t))
  | 35 => some (.btreeSet (.contains t))
  | 36 => some (.btreeSet (.insert t))
  | _ => none

/-- The core operation that has a number. -/
@[expose] def opOf : OpCode → Option CoreCallOp
  | .plain n => plainOf n
  | .int n w s => intOf n w s
  | .ty n t => tyOf n t
  | .tys n t u =>
    match n with
    | 0 => some (.tryBranchResult t u)
    | 1 => some (.fromResidualResult t u)
    | 2 => some (.resultIsOk t u)
    | 3 => some (.resultIsErr t u)
    | 4 => some (.resultUnwrap t u)
    | _ => none
  | .sized n t len =>
    match n with
    | 0 => some (.sliceAsChunksMut t len)
    | 1 => some (.arrayEq t len)
    | 2 => some (.sliceFirstChunk t len)
    | 3 => some (.sliceLastChunk t len)
    | 4 => some (.sliceAsChunks t len)
    | 5 => some (.arrayRefTryFromSlice t len)
    | 6 => some (.arrayTryFromSlice t len)
    | _ => none
  | .ptr n mu t =>
    match n with
    | 0 => some (.sliceIndexRange mu t)
    | 1 => some (.sliceIndexRangeFrom mu t)
    | 2 => some (.sliceIndexRangeTo mu t)
    | 3 => some (.sliceSplitAt mu t)
    | _ => none
  | .cmp w s b => some (.refIntPartialEq w s b)
  | .conv n w s w' s' =>
    match n with
    | 0 => some (.intFrom w s w' s')
    | 1 => some (.intTryFrom w s w' s')
    | _ => none

theorem opOf_code {op : CoreCallOp} {c : OpCode} (h : opCode op = some c) :
    opOf c = some op := by
  induction op with
  | slice op => induction op <;> (injection h with h; subst h; rfl)
  | vec op =>
    induction op with
    | indexRange mu => induction mu <;> (injection h with h; subst h; rfl)
    | fromElem t c z =>
      induction c <;> induction z <;> (injection h with h; subst h; rfl)
    | fromSlice t c => induction c <;> (injection h with h; subst h; rfl)
    | _ => injection h with h; subst h; rfl
  | structural op =>
    induction op with
    | clone t b => induction b <;> (injection h with h; subst h; rfl)
    | eq t b => induction b <;> (injection h with h; subst h; rfl)
    | _ => injection h with h; subst h; rfl
  | btreeSet op => induction op <;> (injection h with h; subst h; rfl)
  | _ => first | (injection h with h; subst h; rfl) | injection h

/-- Whether two integer types are equal. -/
@[expose] noncomputable def intEq (w w' : IntWidth) (s s' : Bool) : Bool :=
  MirTy.beq (.int w s) (.int w' s')

theorem intEq_sound {w w' : IntWidth} {s s' : Bool}
    (h : intEq w w' s s' = true) : w = w' ∧ s = s' := by
  have h' := AutoV2.mirTy_beq_sound _ _ h
  injection h' with h1 h2
  exact ⟨h1, h2⟩

/-- Whether two numbered operations are equal. -/
@[expose] noncomputable def codeEq (a b : OpCode) : Bool :=
  match a with
  | .plain n =>
    match b with
    | .plain n' => Nat.beq n n'
    | .int _ _ _ | .ty _ _ | .tys _ _ _ | .sized _ _ _ | .ptr _ _ _
    | .cmp _ _ _ | .conv _ _ _ _ _ => false
  | .int n w s =>
    match b with
    | .int n' w' s' => Nat.beq n n' && intEq w w' s s'
    | .plain _ | .ty _ _ | .tys _ _ _ | .sized _ _ _ | .ptr _ _ _
    | .cmp _ _ _ | .conv _ _ _ _ _ => false
  | .ty n t =>
    match b with
    | .ty n' t' => Nat.beq n n' && MirTy.beq t t'
    | .plain _ | .int _ _ _ | .tys _ _ _ | .sized _ _ _ | .ptr _ _ _
    | .cmp _ _ _ | .conv _ _ _ _ _ => false
  | .tys n t u =>
    match b with
    | .tys n' t' u' => Nat.beq n n' && (MirTy.beq t t' && MirTy.beq u u')
    | .plain _ | .int _ _ _ | .ty _ _ | .sized _ _ _ | .ptr _ _ _
    | .cmp _ _ _ | .conv _ _ _ _ _ => false
  | .sized n t l =>
    match b with
    | .sized n' t' l' => Nat.beq n n' && (MirTy.beq t t' && Nat.beq l l')
    | .plain _ | .int _ _ _ | .ty _ _ | .tys _ _ _ | .ptr _ _ _
    | .cmp _ _ _ | .conv _ _ _ _ _ => false
  | .ptr n mu t =>
    match b with
    | .ptr n' mu' t' =>
      Nat.beq n n' && (Mutability.beq mu mu' && MirTy.beq t t')
    | .plain _ | .int _ _ _ | .ty _ _ | .tys _ _ _ | .sized _ _ _
    | .cmp _ _ _ | .conv _ _ _ _ _ => false
  | .cmp w s c =>
    match b with
    | .cmp w' s' c' => intEq w w' s s' && boolEq c c'
    | .plain _ | .int _ _ _ | .ty _ _ | .tys _ _ _ | .sized _ _ _
    | .ptr _ _ _ | .conv _ _ _ _ _ => false
  | .conv n w s u t =>
    match b with
    | .conv n' w' s' u' t' =>
      Nat.beq n n' && (intEq w w' s s' && intEq u u' t t')
    | .plain _ | .int _ _ _ | .ty _ _ | .tys _ _ _ | .sized _ _ _
    | .ptr _ _ _ | .cmp _ _ _ => false

theorem codeEq_sound {a b : OpCode} (h : codeEq a b = true) : a = b := by
  induction a <;> induction b <;> first
    | (exact congrArg OpCode.plain (nat_eq_of_beq h))
    | (have h1 := nat_eq_of_beq (bool_and_left h)
       have h2 := intEq_sound (bool_and_right h)
       rw [h1, h2.1, h2.2])
    | (have h1 := nat_eq_of_beq (bool_and_left h)
       have h2 := AutoV2.mirTy_beq_sound _ _ (bool_and_right h)
       rw [h1, h2])
    | (have h1 := nat_eq_of_beq (bool_and_left h)
       have h2 := AutoV2.mirTy_beq_sound _ _ (bool_and_left (bool_and_right h))
       have h3 := AutoV2.mirTy_beq_sound _ _
         (bool_and_right (bool_and_right h))
       rw [h1, h2, h3])
    | (have h1 := nat_eq_of_beq (bool_and_left h)
       have h2 := AutoV2.mirTy_beq_sound _ _ (bool_and_left (bool_and_right h))
       have h3 := nat_eq_of_beq (bool_and_right (bool_and_right h))
       rw [h1, h2, h3])
    | (have h1 := nat_eq_of_beq (bool_and_left h)
       have h2 := mutEq_sound (bool_and_left (bool_and_right h))
       have h3 := AutoV2.mirTy_beq_sound _ _
         (bool_and_right (bool_and_right h))
       rw [h1, h2, h3])
    | (have h1 := intEq_sound (bool_and_left h)
       have h2 := boolEq_sound (bool_and_right h)
       rw [h1.1, h1.2, h2])
    | (have h1 := nat_eq_of_beq (bool_and_left h)
       have h2 := intEq_sound (bool_and_left (bool_and_right h))
       have h3 := intEq_sound (bool_and_right (bool_and_right h))
       rw [h1, h2.1, h2.2, h3.1, h3.2])
    | injection h

/-- Whether two core operations are the same supported operation. -/
@[expose] noncomputable def coreEq (a b : CoreCallOp) : Bool :=
  match opCode a with
  | some c =>
    match opCode b with
    | some c' => codeEq c c'
    | none => false
  | none => false

theorem coreEq_sound {a b : CoreCallOp} (h : coreEq a b = true) : a = b := by
  unfold coreEq at h
  induction ha : opCode a with
  | none => rw [ha] at h; injection h
  | some c =>
    induction hb : opCode b with
    | none => rw [ha, hb] at h; injection h
    | some c' =>
      rw [ha, hb] at h
      have hc := codeEq_sound h
      subst hc
      have h1 := opOf_code ha
      rw [opOf_code hb] at h1
      injection h1 with h1
      exact h1.symm

/-- Whether two effects are the same. -/
@[expose] noncomputable def effEq (a b : Eff) : Bool :=
  match a with
  | .dealloc n =>
    match b with
    | .dealloc n' => Nat.beq n n'
    | .alloc _ _ | .promote _ _ | .store _ _ _ | .core _ _ _ => false
  | .alloc d c =>
    match b with
    | .alloc d' c' => MirTy.beq d d' && operandEq (.constant c) (.constant c')
    | .dealloc _ | .promote _ _ | .store _ _ _ | .core _ _ _ => false
  | .promote t n =>
    match b with
    | .promote t' n' => MirTy.beq t t' && optNatEq n n'
    | .dealloc _ | .alloc _ _ | .store _ _ _ | .core _ _ _ => false
  | .store dst d n =>
    match b with
    | .store dst' d' n' =>
      placeEq dst dst' && (MirTy.beq d d' && Nat.beq n n')
    | .dealloc _ | .alloc _ _ | .promote _ _ | .core _ _ _ => false
  | .core op as d =>
    match b with
    | .core op' as' d' =>
      coreEq op op' && (listEq operandEq as as' && MirTy.beq d d')
    | .dealloc _ | .alloc _ _ | .promote _ _ | .store _ _ _ => false

theorem effEq_sound {a b : Eff} (h : effEq a b = true) : a = b := by
  induction a with
  | dealloc n =>
    induction b with
    | dealloc n' => exact congrArg Eff.dealloc (nat_eq_of_beq h)
    | _ => injection h
  | alloc d c =>
    induction b with
    | alloc d' c' =>
      have h1 := AutoV2.mirTy_beq_sound _ _ (bool_and_left h)
      have h2 := operandEq_sound (bool_and_right h)
      injection h2 with h2
      rw [h1, h2]
    | _ => injection h
  | promote t n =>
    induction b with
    | promote t' n' =>
      have h1 := AutoV2.mirTy_beq_sound _ _ (bool_and_left h)
      have h2 := bool_and_right h
      subst h1
      induction n with
      | none =>
        induction n' with
        | none => rfl
        | some j => injection h2
      | some i =>
        induction n' with
        | none => injection h2
        | some j => rw [nat_eq_of_beq h2]
    | _ => injection h
  | store dst d n =>
    induction b with
    | store dst' d' n' =>
      have h1 := placeEq_sound (bool_and_left h)
      have h2 := AutoV2.mirTy_beq_sound _ _ (bool_and_left (bool_and_right h))
      have h3 := nat_eq_of_beq (bool_and_right (bool_and_right h))
      rw [h1, h2, h3]
    | _ => injection h
  | core op as d =>
    induction b with
    | core op' as' d' =>
      have h1 := coreEq_sound (bool_and_left h)
      have h2 := listEq_sound operandEq_sound (bool_and_left (bool_and_right h))
      have h3 := AutoV2.mirTy_beq_sound _ _
        (bool_and_right (bool_and_right h))
      rw [h1, h2, h3]
    | _ => injection h

end Anneal.EquivV2
