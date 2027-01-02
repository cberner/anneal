-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.InitLemmas
public import Anneal.MirWp.V2StepShield

public section

/-!
# Integer slice loops in Profile v2

Use `Site.terminates` with the MIR call site, a proof reaching it, and
one invariant. At each call prove the receiver's memory facts, prove the
body reestablishes the invariant on the stored cursor, and prove the exit
continuation. The rule executes the iterator operation and proves the
iteration bound internally. It works for Iter, IterMut, Enumerate, Zip
and ChunksExact.

`IntSliceCursor.bound` also applies separately to traces of the checked
cursor operation. It bounds successful yields only. `Site.terminates`
requires all memory operations, including cursor stores, to succeed.

For proofs that separate termination from safety, use `Site.bounded`.
The setup, body and exit must take at most `budget` steps apiece and
the body must preserve the stored cursor. The resulting bound on steps
is `(n + 1) * (budget + 1) + budget`, even on paths that fault. It
implies `Site.noDivergence` and, for a well-formed query, existence of a
terminal behavior (`Site.terminatesOfWellFormed`).
-/

namespace Anneal.LoopInvV2.Slice

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas

/-- A valid integer slice permits advancing through any prefix,
including the empty slice with a non-provenance pointer. -/
theorem slicePrefixAdd {m : MemoryState} {mutable : Bool}
    {size align count : Nat} {base : PtrVal} {len : UInt64} {a : Option Allocation}
    (valid : sliceRefRawCheck m mutable size align base len = .ok a)
    (bounded : count ≤ len.toNat) :
    ∃ tail, ptrAddInMem m size base count = .ok tail := by
  unfold sliceRefRawCheck at valid
  unfold ptrAddInMem
  dsimp only at valid
  dsimp only
  have delta := Nat.mul_le_mul_right size bounded
  cases limit : Nat.blt (len.toNat * size) isizeMaxBytes with
  | false => rw [limit] at valid; cases valid
  | true =>
    have fit := Nat.lt_of_le_of_lt delta ((nat_blt_iff _ _).mp limit)
    rw [nat_blt_true fit]
    rw [limit] at valid
    rw [ite_bool_false (rfl : (!true) = false)] at valid
    rw [ite_bool_false (rfl : (!true) = false)]
    cases id : base.allocId with
    | none =>
      rw [id] at valid
      dsimp only at valid
      cases h : Nat.beq base.offsetBytes.toNat 0 || Nat.blt 0 (len.toNat * size) with
      | true => rw [ite_bool_true h] at valid; cases valid
      | false =>
        have zero := Nat.eq_zero_of_le_zero
          (Nat.le_trans delta ((nat_blt_false_iff _ _).mp (bool_or_eq_false h).2))
        dsimp only
        rw [zero]
        exact ⟨base, rfl⟩
    | some aid =>
      rw [id] at valid
      dsimp only at valid
      dsimp only
      cases find : findAllocation aid m.allocations with
      | none => rw [find] at valid; cases valid
      | some alloc =>
        rw [find] at valid
        dsimp only at valid
        dsimp only
        cases bad : !alloc.live ||
            !isInBounds alloc base.offsetBytes.toNat (len.toNat * size) ||
            !isAligned alloc base.offsetBytes.toNat align with
        | true => rw [ite_bool_true bad] at valid; cases valid
        | false =>
          let ⟨live, ok⟩ := bool_or_eq_false (bool_or_eq_false bad).1
          have bound := (nat_ble_iff _ _).mp
            (show Nat.ble (base.offsetBytes.toNat + len.toNat * size)
              alloc.bytes.length = true from bool_not_false_eq_true ok)
          have within := Nat.le_trans (Nat.add_le_add_left delta _) bound
          rw [live, Nat.ble_eq_true_of_le within]
          exact ⟨_, rfl⟩

/-- Consuming a prefix advances the data pointer in the same allocation
and removes exactly the requested number of elements. -/
structure Prefix (m : MemoryState) (w : IntWidth) (p : PtrVal)
    (len : UInt64) (count : Nat) (q : PtrVal) (k : UInt64) : Prop where
  address : ptrAddInMem m w.byteSize p count = .ok q
  positive : 0 < count
  length : count + k.toNat = len.toNat

theorem Prefix.shorter {m : MemoryState} {w : IntWidth} {p q : PtrVal}
    {len k : UInt64} {count : Nat} (h : Prefix m w p len count q k) :
    k.toNat < len.toNat := by
  rw [← h.length]
  exact Nat.lt_add_of_pos_left h.positive

private theorem takeIntSlice {m : MemoryState} {mu : Mutability}
    {w : IntWidth} {s : Bool} {p : PtrVal} {len : UInt64}
    (count : Nat) (chunks : Bool)
    (valid : refsValidInMem m (.ref mu (.slice (.int w s)))
      (.slicePtr p len) = true) :
    (sliceIteratorTake m (.int w s) (.slicePtr p len) count chunks = .ok none ∧
      (count = 0 ∨ len.toNat < count)) ∨
    ∃ q k, sliceIteratorTake m (.int w s) (.slicePtr p len) count chunks =
        .ok (some ((if chunks then .slicePtr p (UInt64.ofNat count) else .ptr p),
          .slicePtr q k)) ∧
      Prefix m w p len count q k := by
  unfold refsValidInMem at valid
  unfold refValidInMem at valid
  dsimp only at valid
  unfold sliceIteratorTake
  dsimp only
  cases layout : layoutOfTyV2 (.int w s) with
  | none => rw [layout] at valid; cases valid
  | some lay =>
    rw [layout] at valid
    dsimp only at valid
    dsimp only
    unfold sliceFromRawPartsCheck at valid
    dsimp only at valid
    cases hr : sliceRefRawCheck m (Mutability.beq mu .mut) lay.size lay.alignLog2 p len with
    | error k => rw [hr] at valid; cases valid
    | ok a =>
      cases step : sliceIteratorStep len.toNat count with
      | none =>
        refine Or.inl ⟨rfl, ?_⟩
        cases h : Nat.blt 0 count && Nat.ble count len.toNat with
        | true => simp [sliceIteratorStep, h] at step
        | false =>
          cases (bool_and_eq_false_iff _ _).mp h with
          | inl z => exact Or.inl (Nat.eq_zero_of_le_zero ((nat_blt_false_iff _ _).mp z))
          | inr lt => exact Or.inr ((nat_ble_false_iff _ _).mp lt)
      | some n =>
        have ok : (Nat.blt 0 count && Nat.ble count len.toNat) = true := by
          cases h : Nat.blt 0 count && Nat.ble count len.toNat with
          | true => rfl
          | false => simp [sliceIteratorStep, h] at step
        have diff : n = len.toNat - count := by
          simp [sliceIteratorStep, ok] at step
          exact step.symm
        let ⟨_, bound⟩ := (bool_and_iff _ _).mp ok
        let ⟨q, hq⟩ := slicePrefixAdd hr ((nat_ble_iff _ _).mp bound)
        dsimp only
        rw [hq]
        rw [bool_and_iff, nat_blt_iff, nat_ble_iff] at ok
        have lt : n < len.toNat := by
          rw [diff]
          exact Nat.sub_lt (Nat.lt_of_lt_of_le ok.1 ok.2) ok.1
        have size : lay.size = w.byteSize := by
          change some (intLayout w) = some lay at layout
          cases layout
          cases w <;> rfl
        rw [size] at hq
        refine Or.inr ⟨_, _, rfl, hq, ok.1, ?_⟩
        rw [u64_toNat_ofNat_of_lt (Nat.lt_trans lt (u64_toNat_lt len)), diff]
        exact Nat.add_sub_of_le ok.2

/-- The cursor read through a mutable receiver. Its index bounds the
remaining yields in elements of the first slice, even when a zip or
an incomplete final chunk stops iteration early. -/
inductive IntSliceCursor : MirTy → Val → Nat → Prop where
  | iter (l : StructLayout) (mu : Mutability) (w : IntWidth) (s : Bool)
      (p : PtrVal) (len : UInt64) :
    IntSliceCursor (.struct_ l [.ref mu (.slice (.int w s))])
      (.tuple [.slicePtr p len]) len.toNat
  | enumerate (l : StructLayout) (mu : Mutability) (w : IntWidth) (s : Bool)
      (p : PtrVal) (len : UInt64) (i : ScalarVal) :
    IntSliceCursor (.struct_ l [.ref mu (.slice (.int w s)), .int .isize false])
      (.tuple [.slicePtr p len, .scalar i]) len.toNat
  | zip (l : StructLayout) (mu nu : Mutability) (w z : IntWidth) (s t : Bool)
      (p : PtrVal) (len : UInt64) (q : PtrVal) (right : UInt64) :
    IntSliceCursor
      (.struct_ l [.ref mu (.slice (.int w s)), .ref nu (.slice (.int z t))])
      (.tuple [.slicePtr p len, .slicePtr q right]) len.toNat
  | chunks (l : StructLayout) (w : IntWidth) (s : Bool)
      (p : PtrVal) (len : UInt64) (width : ScalarVal) :
    IntSliceCursor
      (.struct_ l [.ref .shared (.slice (.int w s)), .int .isize false, .unit])
      (.tuple [.slicePtr p len, .scalar width, .unit]) len.toNat

/-- Exact exit conditions. A zero-width chunks cursor can never be
constructed by a successful `chunks_exact` call. -/
inductive Exhausted : Val → Prop where
  | first {p : PtrVal} {n : UInt64} {rest : List Val} (empty : n.toNat < 1) :
    Exhausted (.tuple (.slicePtr p n :: rest))
  | second {a : Val} {p : PtrVal} {n : UInt64} (empty : n.toNat < 1) :
    Exhausted (.tuple [a, .slicePtr p n])
  | incomplete {p : PtrVal} {n : UInt64} {width : ScalarVal}
      (short : width.bits.toNat = 0 ∨ n.toNat < width.bits.toNat) :
    Exhausted (.tuple [.slicePtr p n, .scalar width, .unit])

/-- The value delivered to the body and the updated cursor. This is the
proof author's view of a successful call. For zip, both prefixes advance. -/
inductive Yielded (m : MemoryState) : MirTy → Val → Val → Val → Prop where
  | iter {l : StructLayout} {mu : Mutability} {w : IntWidth} {s : Bool}
      {a b : PtrVal} {n k : UInt64} (step : Prefix m w a n 1 b k) :
    Yielded m (.struct_ l [.ref mu (.slice (.int w s))])
      (.tuple [.slicePtr a n]) (.ptr a) (.tuple [.slicePtr b k])
  | enumerate {l : StructLayout} {mu : Mutability} {w : IntWidth} {s : Bool}
      {a b : PtrVal} {n k : UInt64} {i : ScalarVal} (step : Prefix m w a n 1 b k) :
    Yielded m (.struct_ l [.ref mu (.slice (.int w s)), .int .isize false])
      (.tuple [.slicePtr a n, .scalar i]) (.tuple [.scalar i, .ptr a])
      (.tuple [.slicePtr b k, iteratorUsize (i.bits.toNat + 1)])
  | zip {l : StructLayout} {mu nu : Mutability} {w z : IntWidth} {s t : Bool}
      {a b c d : PtrVal} {n k r j : UInt64}
      (left : Prefix m w a n 1 b k) (right : Prefix m z c r 1 d j) :
    Yielded m
      (.struct_ l [.ref mu (.slice (.int w s)), .ref nu (.slice (.int z t))])
      (.tuple [.slicePtr a n, .slicePtr c r]) (.tuple [.ptr a, .ptr c])
      (.tuple [.slicePtr b k, .slicePtr d j])
  | chunks {l : StructLayout} {w : IntWidth} {s : Bool}
      {a b : PtrVal} {n k : UInt64} {width : ScalarVal}
      (step : Prefix m w a n width.bits.toNat b k) :
    Yielded m
      (.struct_ l [.ref .shared (.slice (.int w s)), .int .isize false, .unit])
      (.tuple [.slicePtr a n, .scalar width, .unit])
      (.slicePtr a (UInt64.ofNat width.bits.toNat))
      (.tuple [.slicePtr b k, .scalar width, .unit])

private theorem oneShort {n : Nat} (h : 1 = 0 ∨ n < 1) : n < 1 := by
  cases h with
  | inl impossible => cases impossible
  | inr lt => exact lt

-- Buffer adapters store borrowed pairs or Cow keys. The ordinary
-- cursor types and the integer slice shapes above use a separate
-- transition, even when they have the same field offsets.
private def intHead : MirTy → Bool
  | .struct_ _ (.ref _ (.slice (.int _ _)) :: _) => true
  | _ => false

private theorem ordinary (ty : MirTy) (h : intHead ty = true) :
    isBufferCursorV2 ty = false := by
  unfold isBufferCursorV2
  induction ty using isBufferCursorWith.fun_cases with
  | case1 id e | case2 id e =>
    change (sliceIteratorIdV2 id && (isByteCow e || isBytePairV2 e)) = false
    cases e <;> first | exact Bool.and_false _ | cases h
  | case3 id e _ =>
    change (sliceIteratorIdV2 id && isByteCow e) = false
    cases e <;> first | exact Bool.and_false _ | cases h
  | case4 id e _ =>
    change (sliceIteratorIdV2 id && isBytePairV2 e) = false
    cases e <;> first | exact Bool.and_false _ | cases h
  | case5 t a b c d => exact isBufferCursorWith.eq_5 isBytePairV2 t a b c d

/-- A call on a valid cursor either selects the exit discriminant, or
yields a payload and a strictly smaller cursor of the original type.
This includes pointer arithmetic in the supplied memory. -/
theorem IntSliceCursor.advance {ty : MirTy} {v : Val} {n : Nat}
    {m : MemoryState} {p : PtrVal}
    (cursor : IntSliceCursor ty v n)
    (valid : refsValidInMem m ty v = true)
    (apart : spansPairwiseDisjoint
      (valueAccessSpansList m [.ref .mut ty, ty] [.ptr p, v]) = true) :
    (sliceNextValue m ty p v = .ok (.optionVal none, v) ∧ Exhausted v) ∨
    ∃ x tail k, sliceNextValue m ty p v = .ok (.optionVal (some x), tail) ∧
      Yielded m ty v x tail ∧ IntSliceCursor ty tail k ∧ k < n := by
  have guard : (!refsValidInMem m ty v || !spansPairwiseDisjoint
      (valueAccessSpansList m [.ref .mut ty, ty] [.ptr p, v])) = false := by
    rw [valid, apart]; rfl
  unfold sliceNextValue
  have head : intHead ty = true := by cases cursor <;> rfl
  rw [ite_bool_false guard, ite_bool_false (ordinary ty head)]
  cases cursor with
  | iter l mu w s a len =>
    dsimp only
    have h : refsValidInMem m (.ref mu (.slice (.int w s)))
        (.slicePtr a len) = true := bool_and_left valid
    cases takeIntSlice 1 false h with
    | inl stop => rw [stop.1]; exact Or.inl ⟨rfl, .first (oneShort stop.2)⟩
    | inr step =>
      let ⟨_, _, ok, pre⟩ := step
      rw [ok]
      exact Or.inr ⟨_, _, _, rfl, .iter pre,
        .iter _ _ _ _ _ _, pre.shorter⟩
  | enumerate l mu w s a len i =>
    dsimp only
    have h : refsValidInMem m (.ref mu (.slice (.int w s)))
        (.slicePtr a len) = true := bool_and_left valid
    cases takeIntSlice 1 false h with
    | inl stop => rw [stop.1]; exact Or.inl ⟨rfl, .first (oneShort stop.2)⟩
    | inr step =>
      let ⟨_, _, ok, pre⟩ := step
      rw [ok]
      exact Or.inr ⟨_, _, _, rfl, .enumerate pre,
        .enumerate _ _ _ _ _ _ _, pre.shorter⟩
  | chunks l w s a len width =>
    dsimp only
    have h : refsValidInMem m (.ref .shared (.slice (.int w s)))
        (.slicePtr a len) = true := bool_and_left valid
    cases takeIntSlice width.bits.toNat true h with
    | inl stop => rw [stop.1]; exact Or.inl ⟨rfl, .incomplete stop.2⟩
    | inr step =>
      let ⟨_, _, ok, pre⟩ := step
      rw [ok]
      exact Or.inr ⟨_, _, _, rfl, .chunks pre,
        .chunks _ _ _ _ _ _, pre.shorter⟩
  | zip l mu nu w z s t a len b right =>
    dsimp only
    have ha : refsValidInMem m (.ref mu (.slice (.int w s)))
        (.slicePtr a len) = true := bool_and_left valid
    have hb : refsValidInMem m (.ref nu (.slice (.int z t)))
        (.slicePtr b right) = true := bool_and_left (bool_and_right valid)
    cases takeIntSlice 1 false ha with
    | inl stop =>
      cases takeIntSlice 1 false hb with
      | inl done => rw [stop.1, done.1]; exact Or.inl ⟨rfl, .first (oneShort stop.2)⟩
      | inr step =>
        let ⟨_, _, ok, _⟩ := step
        rw [stop.1, ok]; exact Or.inl ⟨rfl, .first (oneShort stop.2)⟩
    | inr step =>
      let ⟨_, _, ok, pre⟩ := step
      cases takeIntSlice 1 false hb with
      | inl stop => rw [ok, stop.1]; exact Or.inl ⟨rfl, .second (oneShort stop.2)⟩
      | inr step' =>
        let ⟨_, _, ok', pre'⟩ := step'
        rw [ok, ok']
        exact Or.inr ⟨_, _, _, rfl, .zip pre pre',
          .zip _ _ _ _ _ _ _ _ _ _ _, pre.shorter⟩

/-- A trace of successful yields from the same cursor, with arbitrary
receiver addresses and arbitrary changes to memory between calls. This
overapproximates execution, so an upper bound here applies even to loops
whose bodies mutate the slice. Faults cannot count as yields. -/
@[expose] def AdvancesTo (ty : MirTy) (v tail : Val) : Prop :=
  ∃ m ptr item, sliceNextValue m ty ptr v = .ok (.optionVal (some item), tail)

theorem IntSliceCursor.bound {ty : MirTy} {v : Val} {n : Nat}
    (cursor : IntSliceCursor ty v n) (trace : Nat → Val)
    (start : trace 0 = v) :
    ¬ (∀ i, i ≤ n → AdvancesTo ty (trace i) (trace (i + 1))) := by
  have shorter : ∀ v k tail, IntSliceCursor ty v k → AdvancesTo ty v tail →
      ∃ j, IntSliceCursor ty tail j ∧ j < k := by
    intro v k tail cur h
    let ⟨m, ptr, item, step⟩ := h
    cases guard : !refsValidInMem m ty v || !spansPairwiseDisjoint
        (valueAccessSpansList m [.ref .mut ty, ty] [.ptr ptr, v]) with
    | true =>
      unfold sliceNextValue at step
      rw [ite_bool_true guard] at step; cases step
    | false =>
      let ⟨hv, ha⟩ := bool_or_eq_false guard
      cases cur.advance (bool_not_false_eq_true hv) (bool_not_false_eq_true ha) with
      | inl done => rw [done.1] at step; cases step
      | inr more =>
        let ⟨_, _, j, ok, _, next, lt⟩ := more
        rw [ok] at step
        cases step
        exact ⟨j, next, lt⟩
  intro yields
  have go : ∀ i, i ≤ n + 1 → ∃ k, IntSliceCursor ty (trace i) k ∧ i + k ≤ n := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [start]
      exact ⟨_, cursor, by rw [Nat.zero_add]; exact Nat.le_refl _⟩
    | succ i ih =>
      intro h
      have le := Nat.le_of_succ_le_succ h
      let ⟨k, cur, hk⟩ := ih (Nat.le_succ_of_le le)
      let ⟨j, next, lt⟩ := shorter _ k _ cur (yields i le)
      refine ⟨j, next, ?_⟩
      rw [Nat.succ_add]
      exact Nat.le_trans (Nat.add_le_add_left lt i) hk
  let ⟨_, _, h⟩ := go (n + 1) (Nat.le_refl _)
  exact Nat.not_succ_le_self n (Nat.le_trans (Nat.le_add_right _ _) h)

/-- Static result type of the ordinary slice loop, checked once per site.
A buffer Take can use the same fields as Enumerate but yields another
item type and can change its budget even on exhaustion. -/
@[expose] def Typed (ty dst : MirTy) : Prop :=
  ∃ item, sliceIteratorItem ty = some item ∧
    (isSliceIteratorState ty && !isBufferCursorV2 ty) = true ∧
    MirTy.beq dst (.option item) = true

private theorem plainCursor {ty : MirTy}
    (s : (isSliceIteratorState ty && !isBufferCursorV2 ty) = true) :
    isBufferCursorV2 ty = false := by
  have h := bool_and_right s
  cases e : isBufferCursorV2 ty with
  | false => rfl
  | true => rw [e] at h; cases h

/-- Checked memory read of the iterator receiver immediately
after evaluating the argument of a `sliceNext` call. -/
structure Receiver (ty : MirTy) (m : MemoryState) (ptr : PtrVal)
    (place : MemPlace) (v : Val) : Prop where
  valid : refValidInMem m .mut ty (.ptr ptr) = .ok ()
  load : ∃ lay, layoutOfTyV2 ty = some lay ∧
    loadMutSwapEndpointV2 m ty lay ptr = .ok (some place, v)
  refs : refsValidInMem m ty v = true
  apart : spansPairwiseDisjoint
    (valueAccessSpansList m [.ref .mut ty, ty] [.ptr ptr, v]) = true

private theorem dispatch {ty dst : MirTy} {m : MemoryState}
    {ptr : PtrVal} (typed : Typed ty dst) :
    execCoreCallOpWithMemOutcome m .sliceNext [(.ref .mut ty, .ptr ptr)] dst =
      CoreCallOutcome.ofExcept
        (execIteratorNext m ty ptr (sliceNextValue m ty ptr)
          (storeIndirectV2 m ty)) := by
  change execSliceIterator m .sliceNext [(.ref .mut ty, .ptr ptr)] dst = _
  let ⟨item, get, state, eq⟩ := typed
  unfold execSliceIterator
  dsimp only
  unfold cursorItemWith
  rw [ite_bool_false (plainCursor state), get]
  dsimp only
  rw [bool_and_left state, eq]
  rfl

-- Take can spend one unit even when it yields no item. In all other
-- cases the unchanged receiver needs no write.
@[expose] noncomputable def onEmpty (ty : MirTy) (v : Val)
    (write skip : Except FaultKind (Val × MemoryState)) :=
  match ty, v with
  | .struct_ _ [_, .int .isize false], .tuple [_, .scalar n] =>
    if isBufferCursorV2 ty && !Nat.beq n.bits.toNat 0 then write else skip
  | _, _ => skip

theorem onEmpty_plain (ty : MirTy) (v : Val)
    (write skip : Except FaultKind (Val × MemoryState)) (h : isBufferCursorV2 ty = false) :
    onEmpty ty v write skip = skip := by
  induction ty, v using onEmpty.fun_cases with
  | case1 _ _ _ _ =>
    rw [onEmpty.eq_1, h]
    rfl
  | case2 _ _ _ _ =>
    rw [onEmpty.eq_1, h]
    rfl
  | case3 t x ne => exact onEmpty.eq_2 t x write skip ne

private theorem noWrite {ty dst : MirTy} (typed : Typed ty dst)
    (m : MemoryState) (v : Val) (place : MemPlace) :
    onEmpty ty v
      (match storeIndirectV2 m ty place v with
       | .error k => .error k
       | .ok m1 => .ok (.optionVal none, m1))
      (.ok (.optionVal none, m)) = .ok (.optionVal none, m) := by
  let ⟨_, _, state, _⟩ := typed
  exact onEmpty_plain ty v _ _ (plainCursor state)

theorem Receiver.stop {ty dst : MirTy} {m : MemoryState}
    {ptr : PtrVal} {place : MemPlace} {v : Val}
    (ready : Receiver ty m ptr place v) (typed : Typed ty dst)
    (h : sliceNextValue m ty ptr v = .ok (.optionVal none, v)) :
    execCoreCallOpWithMemOutcome m .sliceNext [(.ref .mut ty, .ptr ptr)] dst =
      .ok (.optionVal none) m := by
  let ⟨_, layout, load⟩ := ready.load
  rw [dispatch typed]
  unfold execIteratorNext
  rw [ready.valid, layout]
  dsimp only
  rw [load]
  dsimp only
  rw [h]
  exact congrArg CoreCallOutcome.ofExcept (noWrite typed m v place)

theorem Receiver.yielded {ty dst : MirTy} {m m' : MemoryState}
    {ptr : PtrVal} {place : MemPlace} {v item tail : Val}
    (ready : Receiver ty m ptr place v) (typed : Typed ty dst)
    (h : sliceNextValue m ty ptr v = .ok (.optionVal (some item), tail))
    (store : storeIndirectV2 m ty place tail = .ok m') :
    execCoreCallOpWithMemOutcome m .sliceNext [(.ref .mut ty, .ptr ptr)] dst =
      .ok (.optionVal (some item)) m' := by
  let ⟨_, layout, load⟩ := ready.load
  rw [dispatch typed]
  unfold execIteratorNext
  rw [ready.valid, layout]
  dsimp only
  rw [load]
  dsimp only
  rw [h]
  dsimp only
  rw [store]
  rfl

/-- Static facts at the `Iterator::next` terminator of a captured loop.
Keep the concrete program in the type so that a certificate for one site
cannot be used to justify a different program. -/
structure Site (p : Program) (ty : MirTy) where
  id : DefId
  block : BasicBlockId
  index : Nat
  src : Nat
  dst : Nat
  dstTy : MirTy
  target : BasicBlockId
  body : Body
  active : ∀ l, activeFrameBody p (frameV2 id block index l) = some body
  lookup : ∃ bb uw,
    Trusted.MirSemantics.getElem? body.basicBlocks block = some bb ∧
    Trusted.MirSemantics.getElem? bb.statements index = none ∧
    Nat.beq index bb.statements.length = true ∧
    bb.terminator = .coreCall .sliceNext [.move ⟨src, []⟩] ⟨dst, []⟩ (some target) uw
  source : Trusted.MirSemantics.getElem? body.locals src = some (.ref .mut ty)
  result : Trusted.MirSemantics.getElem? body.locals dst = some dstTy
  typed : Typed ty dstTy

namespace Site

variable {p : Program} {ty : MirTy}

abbrev args (site : Site p ty) : List Operand := [.move ⟨site.src, []⟩]

abbrev place (site : Site p ty) : Place := ⟨site.dst, []⟩

abbrev before (site : Site p ty) (cm : CallerMemory) (locals : List LocalSlot)
    (mem : MemoryState) : State :=
  stateV2 (frameV2 site.id site.block site.index locals) cm mem

abbrev after (site : Site p ty) (cm : CallerMemory) (locals : List LocalSlot)
    (mem : MemoryState) : State :=
  stateV2 (frameV2 site.id site.target 0 locals) cm mem

theorem step (site : Site p ty) (cm : CallerMemory) {l l₁ l₂ : List LocalSlot}
    {m m₁ m₂ m₃ : MemoryState} {ptr : PtrVal} {value : Val}
    (adm : coreCallOperandsAdmittedV2 l .sliceNext site.args site.place = true)
    (args : evalArgOperandsV2 site.body.locals l m site.args =
      .ok ([(.ref .mut ty, .ptr ptr)], l₁, m₁))
    (call : execCoreCallOpWithMemOutcome m₁ .sliceNext
      [(.ref .mut ty, .ptr ptr)] site.dstTy = .ok value m₂)
    (write : writePlaceV2 site.body.locals l₁ m₂ site.place site.dstTy value =
      .ok (l₂, m₃)) :
    evalStepV2 p (site.before cm l m) = .step (site.after cm l₂ m₃) := by
  let ⟨_, _, bb, stmt, len, term⟩ := site.lookup
  exact evalStepV2_coreCall_ok (site.active l) bb stmt len term rfl
    site.result args call write adm

/-- Obligations for the straight-line fragments between consecutive calls.
In the yield branch, establish that the next call reads the exact cursor
stored by this call. The loop body may change the surrounding memory. -/
@[expose] def Iteration (site : Site p ty) (cm : CallerMemory)
    (Inv : Val → List LocalSlot → MemoryState → Prop)
    (post : TerminalOut → Prop) (v : Val) (l : List LocalSlot)
    (m : MemoryState) : Prop :=
  coreCallOperandsAdmittedV2 l .sliceNext site.args site.place = true ∧
  ∃ ptr place l₁ m₁,
    evalArgOperandsV2 site.body.locals l m site.args =
      .ok ([(.ref .mut ty, .ptr ptr)], l₁, m₁) ∧
    Receiver ty m₁ ptr place v ∧
    (Exhausted v →
      ∃ l₂ m₂,
        writePlaceV2 site.body.locals l₁ m₁ site.place site.dstTy (.optionVal none) =
          .ok (l₂, m₂) ∧
        RunsV2 p post (site.after cm l₂ m₂)) ∧
    (∀ item tail, Yielded m₁ ty v item tail →
      ∃ m₂ l₃ m₃ next mem,
        storeIndirectV2 m₁ ty place tail = .ok m₂ ∧
        writePlaceV2 site.body.locals l₁ m₂ site.place site.dstTy
          (.optionVal (some item)) = .ok (l₃, m₃) ∧
        RunsToV2 p (site.after cm l₃ m₃) (site.before cm next mem) ∧
        Inv tail next mem)

/-- Discharge all repetitions from the invariant at the first call. No
trip count, variant or fuel bound is required of the loop body. -/
theorem runs (site : Site p ty) {cm : CallerMemory}
    {Inv : Val → List LocalSlot → MemoryState → Prop} {post : TerminalOut → Prop}
    (iteration : ∀ v l m, Inv v l m → site.Iteration cm Inv post v l m)
    {v : Val} {l : List LocalSlot} {m : MemoryState} {n : Nat}
    (cursor : IntSliceCursor ty v n) (first : Inv v l m) :
    RunsV2 p post (site.before cm l m) := by
  have go : ∀ fuel v l m n, n < fuel → IntSliceCursor ty v n → Inv v l m →
      RunsV2 p post (site.before cm l m) := by
    intro fuel
    induction fuel with
    | zero =>
      intro v l m n lt
      exact False.elim (Nat.not_lt_zero _ lt)
    | succ f ih =>
      intro v l m n lt cursor inv
      let ⟨adm, _, _, _, _, args, ready, exit, body⟩ := iteration v l m inv
      cases cursor.advance ready.refs ready.apart with
      | inl stop =>
        let ⟨_, _, write, finish⟩ := exit stop.2
        exact runsV2_step (site.step cm adm args (ready.stop site.typed stop.1) write) finish
      | inr more =>
        let ⟨item, tail, k, yield, payload, smaller, dec⟩ := more
        let ⟨_, _, _, _, _, store, write, back, inv'⟩ := body item tail payload
        exact runsV2_step
          (site.step cm adm args (ready.yielded site.typed yield store) write)
          (runsToV2_runsV2 back
            (ih _ _ _ k (Nat.lt_of_lt_of_le dec (Nat.le_of_lt_succ lt))
              smaller inv'))
  exact go _ v l m n (Nat.lt_succ_self _) cursor first

/-- The setup, one iteration and the exit suffice for fault-free total
correctness at arbitrary input lengths. -/
theorem terminates (site : Site p ty) {q : Query} {start : State}
    {Inv : Val → List LocalSlot → MemoryState → Prop} {post : TerminalOut → Prop}
    {v : Val} {l : List LocalSlot} {m : MemoryState} {n : Nat}
    (init : initStateV2 p q = .ok start)
    (enter : RunsToV2 p start (site.before q.callerMem l m))
    (cursor : IntSliceCursor ty v n) (first : Inv v l m)
    (iteration : ∀ v l m, Inv v l m → site.Iteration q.callerMem Inv post v l m) :
    SatisfiesPostV2 p q post ∧ ¬ DivergesV2 p q ∧
      ∃ out, BehaviorV2 p q out ∧ post out := by
  let ⟨_, exec⟩ := execProgV2_of_runsV2 init
    (runsToV2_runsV2 enter (site.runs iteration cursor first))
  exact wellFormed_and_spec_of_execV2_base p q _ post exec

/-- A finite straight-line segment. Every continuing execution reaches
the checkpoint within the given number of steps. A path that faults,
returns or aborts before the checkpoint is also finite. -/
inductive Segment (p : Program) (checkpoint : State → Prop) : Nat → State → Prop where
  | here {n : Nat} {s : State} (h : checkpoint s) : Segment p checkpoint n s
  | next {n : Nat} {s : State}
      (step : ∀ t, StepV2 p s (.step t) → Segment p checkpoint n t) :
    Segment p checkpoint (n + 1) s

private theorem Segment.onTrace {checkpoint : State → Prop} {s : State}
    {n : Nat} (segment : Segment p checkpoint n s)
    (trace : Nat → State)
    (steps : ∀ i, StepV2 p (trace i) (.step (trace (i + 1))))
    {i : Nat} (atStart : trace i = s) :
    ∃ j, checkpoint (trace j) := by
  induction segment generalizing i with
  | here h => exact ⟨i, by rw [atStart]; exact h⟩
  | next _ ih =>
    have h := steps i
    rw [atStart] at h
    exact ih _ h rfl

private theorem Segment.pad {checkpoint : State → Prop} {s : State} {n : Nat}
    (segment : Segment p checkpoint n s) (extra : Nat) :
    Segment p checkpoint (extra + n) s := by
  induction segment with
  | here h => exact .here h
  | next _ ih => exact .next fun t step => ih t step

private theorem Segment.append {pre post : State → Prop} {s : State}
    {n k : Nat} (segment : Segment p pre n s)
    (finish : ∀ t, pre t → Segment p post k t) : Segment p post (k + n) s := by
  induction segment with
  | here h =>
    rw [Nat.add_comm]
    exact (finish _ h).pad _
  | next _ ih => exact .next fun t step => ih t step

private theorem Segment.behavior {q : Query} {start s : State} {n : Nat}
    (segment : Segment p (fun _ => False) n s)
    (valid : ∀ t, ReachesV2 p start t → ∃ c, ValidChoiceV2 p t c)
    (noFault : ∀ k, ¬ ReachesResultV2 p q (.fault k))
    (init : initStateV2 p q = .ok start)
    (reach : ReachesV2 p start s) : ∃ out, BehaviorV2 p q out := by
  induction segment with
  | here h => exact False.elim h
  | @next _ s _ ih =>
    let ⟨c, hc⟩ := valid _ reach
    cases eq : evalStepV2Choice p c s with
    | fault k =>
      apply False.elim (noFault k ?_)
      unfold ReachesResultV2
      rw [init]
      exact ⟨_, reach, c, hc, eq⟩
    | done out =>
      refine ⟨out, ?_⟩
      unfold BehaviorV2 ReachesResultV2
      rw [init]
      exact ⟨_, reach, c, hc, eq⟩
    | step t =>
      have h : StepV2 p s (.step t) := ⟨c, hc, eq⟩
      exact ih t h (.tail reach h)

/-- Invert a continuing call. In particular neither a failed store nor
a failed write to the destination can contribute an infinite path. -/
private theorem continuing (site : Site p ty) {cm : CallerMemory}
    {l l₁ : List LocalSlot} {m m₁ : MemoryState} {ptr : PtrVal}
    {t : State}
    (args : evalArgOperandsV2 site.body.locals l m site.args =
      .ok ([(.ref .mut ty, .ptr ptr)], l₁, m₁))
    (step : evalStepV2 p (site.before cm l m) = .step t) :
    ∃ out m₂ l₂ m₃,
      execIteratorNext m₁ ty ptr (sliceNextValue m₁ ty ptr) (storeIndirectV2 m₁ ty) =
        .ok (out, m₂) ∧
      writePlaceV2 site.body.locals l₁ m₂ site.place site.dstTy out = .ok (l₂, m₃) ∧
      t = site.after cm l₂ m₃ := by
  let ⟨_, _, bb, stmt, len, term⟩ := site.lookup
  unfold before at step
  have get : Trusted.MirSemantics.getElem? p.bodies site.id = some site.body :=
    site.active l
  rw [evalStepV2_term get bb stmt len (by rw [term]; rfl)] at step
  unfold evalTerminatorV2 at step
  rw [term] at step
  dsimp only at step
  cases adm : coreCallOperandsAdmittedV2 l .sliceNext site.args site.place with
  | false =>
    rw [ite_bool_true (by rw [show coreCallOperandsAdmittedV2 l .sliceNext
      [.move ⟨site.src, []⟩] ⟨site.dst, []⟩ = false from adm]; rfl)] at step
    cases step
  | true =>
    rw [ite_bool_false (by rw [show coreCallOperandsAdmittedV2 l .sliceNext
      [.move ⟨site.src, []⟩] ⟨site.dst, []⟩ = true from adm]; rfl), site.result] at step
    dsimp only at step
    unfold Site.args at args
    rw [args] at step
    dsimp only at step
    cases h : Trusted.MirSemantics.getElem? l₁ site.dst with
    | none => rw [h] at step; cases step
    | some slot =>
      rw [h] at step
      have proceed : (match CoreCallOutcome.ofExcept
          (execIteratorNext m₁ ty ptr (sliceNextValue m₁ ty ptr) (storeIndirectV2 m₁ ty)) with
          | .ok out m₂ =>
            match writePlaceV2 site.body.locals l₁ m₂ site.place site.dstTy out with
            | .error k => StepResult.fault k
            | .ok (l₂, m₃) => .step (site.after cm l₂ m₃)
          | .fault k => .fault k
          | .panicked => .fault .unsupported) = (.step t : StepResult State TerminalOut) := by
        cases slot with
        | dead => cases step
        | _ =>
          dsimp only at step
          rw [dispatch site.typed] at step
          cases e : execIteratorNext m₁ ty ptr (sliceNextValue m₁ ty ptr)
              (storeIndirectV2 m₁ ty) with
          | error k => rw [e] at step; cases step
          | ok r => rw [e] at step; exact step
      cases e : execIteratorNext m₁ ty ptr (sliceNextValue m₁ ty ptr)
          (storeIndirectV2 m₁ ty) with
      | error k => rw [e] at proceed; cases proceed
      | ok r =>
        let ⟨out, m₂⟩ := r
        rw [e] at proceed
        dsimp only [CoreCallOutcome.ofExcept] at proceed
        cases w : writePlaceV2 site.body.locals l₁ m₂ site.place site.dstTy out with
        | error k => rw [w] at proceed; cases proceed
        | ok r =>
          let ⟨l₂, m₃⟩ := r
          rw [w] at proceed
          cases proceed
          exact ⟨_, _, _, _, rfl, w, rfl⟩

private theorem loaded {ty : MirTy} {m mem : MemoryState}
    {ptr : PtrVal} {out : Val}
    (h : execIteratorNext m ty ptr (sliceNextValue m ty ptr)
        (storeIndirectV2 m ty) = .ok (out, mem)) :
    ∃ place v, Receiver ty m ptr place v := by
  unfold execIteratorNext at h
  cases check : refValidInMem m .mut ty (.ptr ptr) with
  | error _ => rw [check] at h; cases h
  | ok u =>
    cases u
    rw [check] at h
    cases layout : layoutOfTyV2 ty with
    | none => rw [layout] at h; cases h
    | some lay =>
      rw [layout] at h
      dsimp only at h
      cases load : loadMutSwapEndpointV2 m ty lay ptr with
      | error _ => rw [load] at h; cases h
      | ok r =>
        let ⟨loc, v⟩ := r
        rw [load] at h
        cases loc with
        | none => cases h
        | some place =>
          dsimp only at h
          cases guard : !refsValidInMem m ty v || !spansPairwiseDisjoint
              (valueAccessSpansList m [.ref .mut ty, ty] [.ptr ptr, v]) with
          | true =>
            unfold sliceNextValue at h
            rw [ite_bool_true guard] at h; cases h
          | false =>
            let ⟨hv, ha⟩ := bool_or_eq_false guard
            exact ⟨place, v, check, ⟨_, layout, load⟩,
              bool_not_false_eq_true hv, bool_not_false_eq_true ha⟩

/-- The invariant used by a proof that allows faults. -/
@[expose] def AtCursor (site : Site p ty) (cm : CallerMemory)
    (Inv : Val → List LocalSlot → MemoryState → Prop) (v : Val) (s : State) : Prop :=
  ∃ l m, s = site.before cm l m ∧ Inv v l m

/-- Local obligations for excluding infinite execution. Unlike `Iteration`,
these only constrain *continuing* transitions. A failed read, cursor store
or result write needs no proof. In a straight-line fragment, either the
execution stops or the value read at the next call must match the stored
cursor. The budget only bounds the fragments between calls. -/
@[expose] def Preserves (site : Site p ty) (q : Query)
    (first : Val) (budget : Nat) : Prop :=
  ∃ Inv : Val → List LocalSlot → MemoryState → Prop,
    (∀ s, initStateV2 p q = .ok s →
      Segment p (site.AtCursor q.callerMem Inv first) budget s) ∧
    (∀ v l m t, Inv v l m → StepV2 p (site.before q.callerMem l m) (.step t) →
      ∃ ptr l₁ m₁,
        evalArgOperandsV2 site.body.locals l m site.args =
          .ok ([(.ref .mut ty, .ptr ptr)], l₁, m₁) ∧
        (∀ place val, Receiver ty m₁ ptr place val → val = v) ∧
        (Exhausted v → ∀ l₂ m₂,
          writePlaceV2 site.body.locals l₁ m₁ site.place site.dstTy (.optionVal none) =
            .ok (l₂, m₂) →
          Segment p (fun _ => False) budget (site.after q.callerMem l₂ m₂)) ∧
        (∀ place item tail m₂ l₃ m₃, Receiver ty m₁ ptr place v →
          Yielded m₁ ty v item tail →
          storeIndirectV2 m₁ ty place tail = .ok m₂ →
          writePlaceV2 site.body.locals l₁ m₂ site.place site.dstTy
            (.optionVal (some item)) = .ok (l₃, m₃) →
          Segment p (site.AtCursor q.callerMem Inv tail) budget
            (site.after q.callerMem l₃ m₃)))

/-- Bound all paths by one setup, at most `n` yields and a final
exhausted call. Each call adds one step to the segment budget. -/
theorem bounded (site : Site p ty) {q : Query} {v : Val} {n budget : Nat}
    (noChoice : programHasNoChoice p = true)
    (cursor : IntSliceCursor ty v n) (frame : site.Preserves q v budget) :
    ∀ s, initStateV2 p q = .ok s →
      Segment p (fun _ => False) ((n + 1) * (budget + 1) + budget) s := by
  let ⟨Inv, enter, loop⟩ := frame
  have go : ∀ fuel s a k, k < fuel → IntSliceCursor ty a k →
      site.AtCursor q.callerMem Inv a s →
      Segment p (fun _ => False) (fuel * (budget + 1)) s := by
    intro fuel
    induction fuel with
    | zero =>
      intro s a k lt
      exact False.elim (Nat.not_lt_zero _ lt)
    | succ f ih =>
      intro s a k lt cur atCall
      let ⟨l, m, eq, inv⟩ := atCall
      rw [eq, Nat.succ_mul]
      refine .next ?_
      intro t step
      let ⟨ptr, l₁, m₁, args, read, stop, back⟩ := loop _ _ _ _ inv step
      let ⟨c, _, eval⟩ := step
      rw [evalStepV2Choice_eq_of_noChoice noChoice] at eval
      let ⟨out, m₂, l₂, m₃, run, write, finish⟩ := site.continuing args eval
      let ⟨place, val, ready⟩ := loaded run
      have same := read _ _ ready
      cases same
      cases cur.advance ready.refs ready.apart with
      | inl done =>
        have stopped := ready.stop site.typed done.1
        rw [dispatch site.typed, run] at stopped
        cases stopped
        rw [finish]
        exact (stop done.2 _ _ write).pad _
      | inr more =>
        let ⟨item, tail, r, yield, payload, next, dec⟩ := more
        unfold execIteratorNext at run
        let ⟨_, layout, load⟩ := ready.load
        rw [ready.valid, layout] at run
        dsimp only at run
        rw [load] at run
        dsimp only at run
        rw [yield] at run
        dsimp only at run
        cases store : storeIndirectV2 m₁ ty place tail with
        | error _ => rw [store] at run; cases run
        | ok mem =>
          rw [store] at run
          cases run
          have seg := back _ _ _ _ _ _ ready payload store write
          rw [finish]
          exact seg.append fun s there =>
            ih s _ r (Nat.lt_of_lt_of_le dec (Nat.le_of_lt_succ lt)) next there
  intro s init
  exact (enter s init).append fun t first =>
    go _ t v n (Nat.lt_succ_self _) cursor first

/-- The bound excludes divergence under arbitrary choices, including
on queries that fail initialization or later encounter faults. -/
theorem noDivergence (site : Site p ty) {q : Query} {v : Val} {n budget : Nat}
    (noChoice : programHasNoChoice p = true)
    (cursor : IntSliceCursor ty v n) (frame : site.Preserves q v budget) :
    ¬ DivergesV2 p q := by
  intro diverges
  let ⟨s, init, trace, start, steps⟩ := diverges
  let ⟨_, no⟩ := (site.bounded noChoice cursor frame s init).onTrace trace steps start
  exact no

/-- For a well-formed query the same bound guarantees an actual terminal
behavior. A postcondition can separately rule out panic and abort. -/
theorem terminatesOfWellFormed (site : Site p ty) {q : Query} {v : Val} {n budget : Nat}
    (noChoice : programHasNoChoice p = true)
    (cursor : IntSliceCursor ty v n) (frame : site.Preserves q v budget)
    (wf : WellFormedV2 p q) :
    ¬ DivergesV2 p q ∧ ∃ out, BehaviorV2 p q out := by
  let ⟨⟨s, init, valid⟩, noFault⟩ := wf
  exact ⟨site.noDivergence noChoice cursor frame,
    (site.bounded noChoice cursor frame s init).behavior valid noFault init (.refl _)⟩

end Site

end Anneal.LoopInvV2.Slice

end
