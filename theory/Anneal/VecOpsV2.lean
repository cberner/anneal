-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.VecBufV2

public section

namespace Anneal.VecOpsV2

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.VecFrameV2
open Anneal.CallSummaryV2 Anneal.LoopInvV2 Anneal.VecBufV2
open Anneal.MirWp.V2Memory.Internal

/-!
# `Vec` Operations on Integer Elements (`Anneal.VecOpsV2`)

For each modeled operation on a `Vec` of integers, this module proves that a
call on valid arguments either panics or returns a valid value, and says which
allocations it changes. None of them faults, so a safe function that calls them
has no undefined behavior. The lemmas do not say which integers a result or a
buffer holds.

- An operation that takes `&Vec` or `&mut Vec` needs the `VecAtV2` of the
  reference (`vecAt_of_refValid`). One that changes the `Vec` gives a
  `VecStepV2`: the reference is still valid, the new length is known, and only
  the allocations of the handle and of the old buffer have changed. So calls
  can follow each other, for example in a loop.
- An operation that makes a new `Vec` gives a `NewVecV2`.
- An operation that can allocate needs `FreshV2`, which holds at entry
  (`freshV2_entry`) and after every operation here.

`runsV2_coreCall` uses these lemmas to step a function body over a call when a
panic aborts.
-/

/-! ## Common steps -/

theorem exec_vec (m : MemoryState) (op : VecOp) (args : List (MirTy × Val))
    (ty : MirTy) :
    execCoreCallOpWithMemOutcome m (.vec op) args ty =
      execVecOpOutcome m op args ty := rfl

theorem tyBeq (t : MirTy) : MirTy.beq t t = true := mirTy_beq_refl t

/-- A length that an operation returns is a `usize`. -/
theorem check_usize (n : Nat) :
    checkValV2 (usizeScalarVal n) (.int .isize false) = true :=
  checkValV2_int_iff.mpr ⟨_, rfl, truncateBits_idem _ _⟩

/-- `m'` is `m` after an operation on the `Vec` at `p`, whose handle was `vm`:
`p` still refers to a valid `Vec`, now of `n` integers, and of the allocations
of `m` only those of the handle and of the old buffer may have changed. -/
structure VecStepV2 (m m' : MemoryState) (w : IntWidth) (s : Bool)
    (p : PtrVal) (vm : VecModel) (aid : AllocId) (n : Nat) : Prop where
  after : ∃ vm' a', VecAtV2 m' true w s p vm' aid a' ∧ vm'.len.toNat = n
  fresh : FreshV2 m → FreshV2 m'
  framed : FramedV2 (fun id => id = aid ∨ some id = vm.ptr.allocId) m m'

/-- An operation on a `Vec` that does nothing. -/
theorem step_same {m : MemoryState} {w : IntWidth} {s : Bool} {p : PtrVal}
    {vm : VecModel} {aid : AllocId} {a : Allocation}
    (h : VecAtV2 m true w s p vm aid a) :
    VecStepV2 m m w s p vm aid vm.len.toNat :=
  ⟨⟨vm, a, h, rfl⟩, fun hF => hF, fun _ _ hF _ => hF⟩

/-- Writing the handle of the `Vec` at `p` after its buffer may have changed or
moved, which is how every operation that changes a `Vec` ends. -/
theorem step_finish {m m1 : MemoryState} {w : IntWidth} {s : Bool}
    {p : PtrVal} {vm v : VecModel} {aid : AllocId} {a : Allocation}
    (h : VecAtV2 m true w s p vm aid a)
    (hFr : FramedV2 (fun id => some id = vm.ptr.allocId) m m1)
    (hF1 : FreshV2 m → FreshV2 m1)
    (hE : v.elem = .int w s) (hB : IntBufV2 m1 true w v.ptr v.cap v.len)
    (hN : v.ptr.allocId ≠ some aid) :
    ∃ m', writeVecToRef m1 p v = .ok m' ∧
      VecStepV2 m m' w s p vm aid v.len.toNat := by
  have hS : SameAt m m1 aid :=
    sameAt_of_framed hFr h.acc.find (fun hE => h.ne hE.symm)
  let ⟨m', a', hW, hAt, hFr', _, hF'⟩ := h.store hS hE hB hN
  refine ⟨m', hW, ⟨v, a', hAt, rfl⟩, fun hF => hF' (hF1 hF), ?_⟩
  intro id b hF hNot
  exact hFr' id b (hFr id b hF (fun hE => hNot (.inr hE)))
    (fun hE => hNot (.inl hE))

/-! ## `Vec::is_empty`, `Vec::clear`, and `Vec::truncate` -/

theorem vecIsEmpty_int {m : MemoryState} {w : IntWidth} {s : Bool}
    {p : PtrVal} {vm : VecModel} {aid : AllocId} {a : Allocation}
    (h : VecAtV2 m false w s p vm aid a) :
    execCoreCallOpWithMemOutcome m (.vec .isEmpty)
      [(.ref .shared (.vec (.int w s)), .ptr p)] .bool =
        .ok (.bool (Nat.beq vm.len.toNat 0)) m := by
  rw [exec_vec]
  change (match evalVecIsEmpty m (.int w s) p with
    | .error k => CoreCallOutcome.fault k
    | .ok v => .ok v m) = _
  unfold evalVecIsEmpty
  rw [h.read]

theorem evalVecTruncate_int {m : MemoryState} {w : IntWidth} {s : Bool}
    {p : PtrVal} {vm : VecModel} {aid : AllocId} {a : Allocation}
    (h : VecAtV2 m true w s p vm aid a) (n : UInt64) :
    ∃ m', evalVecTruncate m (.int w s) p n = .ok m' ∧
      VecStepV2 m m' w s p vm aid
        (if Nat.ble vm.len.toNat n.toNat = true then vm.len.toNat
          else n.toNat) := by
  unfold evalVecTruncate
  rw [h.read, layout_int]
  dsimp only
  cases hC : Nat.ble vm.len.toNat n.toNat with
  | true => exact ⟨m, rfl, step_same h⟩
  | false =>
    have hLt : n.toNat < vm.len.toNat :=
      (Anneal.InitLemmas.nat_ble_false_iff _ _).mp hC
    have hB : IntBufV2 m true w vm.ptr vm.cap n :=
      h.buf.truncate (Nat.le_of_lt hLt)
    let ⟨m', hW, hStep⟩ := step_finish h (v := { vm with len := n })
      (fun _ _ hF _ => hF) (fun hF => hF) h.elem hB h.ne
    let ⟨q, hQ, _, _, _⟩ := h.buf.advance
      (Nat.le_trans (Nat.le_of_lt hLt) h.buf.len_le)
    refine ⟨m', ?_, hStep⟩
    rw [iteF false rfl, hW, hQ]
    rfl

theorem vecClear_int {m : MemoryState} {w : IntWidth} {s : Bool}
    {p : PtrVal} {vm : VecModel} {aid : AllocId} {a : Allocation}
    (h : VecAtV2 m true w s p vm aid a) :
    ∃ m', execCoreCallOpWithMemOutcome m (.vec .clear)
      [(.ref .mut (.vec (.int w s)), .ptr p)] .unit = .ok .unit m' ∧
      VecStepV2 m m' w s p vm aid 0 := by
  let ⟨m', hE, hS⟩ := evalVecTruncate_int h 0
  refine ⟨m', ?_, ?_⟩
  · rw [exec_vec]
    change unitOutcomeOfExcept (evalVecTruncate m (.int w s) p 0) = _
    rw [hE]
    rfl
  · cases hC : Nat.ble vm.len.toNat (0 : UInt64).toNat with
    | true =>
      rw [hC, iteT true rfl] at hS
      rw [Nat.eq_zero_of_le_zero (Nat.le_of_ble_eq_true hC)] at hS
      exact hS
    | false =>
      rw [hC, iteF false rfl] at hS
      exact hS

theorem vecTruncate_int {m : MemoryState} {w : IntWidth} {s : Bool}
    {p : PtrVal} {vm : VecModel} {aid : AllocId} {a : Allocation}
    (h : VecAtV2 m true w s p vm aid a) (n : ScalarVal) :
    ∃ m', execCoreCallOpWithMemOutcome m (.vec .truncate)
      [(.ref .mut (.vec (.int w s)), .ptr p),
       (.int .isize false, .scalar n)] .unit = .ok .unit m' ∧
      VecStepV2 m m' w s p vm aid
        (if Nat.ble vm.len.toNat (UInt64.ofNat n.bits.toNat).toNat = true
          then vm.len.toNat else (UInt64.ofNat n.bits.toNat).toNat) := by
  let ⟨m', hE, hS⟩ := evalVecTruncate_int h (UInt64.ofNat n.bits.toNat)
  refine ⟨m', ?_, hS⟩
  rw [exec_vec]
  change unitOutcomeOfExcept (evalVecTruncate m (.int w s) p _) = _
  rw [hE]
  rfl

/-! ## `Vec::pop`, `Vec::remove`, and `Vec::swap_remove` -/

theorem ofNat_pred {x : UInt64} (k : Nat) :
    (UInt64.ofNat (x.toNat - k)).toNat = x.toNat - k :=
  ofNat_toNat (Nat.lt_of_le_of_lt (Nat.sub_le _ _) x.toBitVec.isLt)

theorem eq_pred {a b : Nat} (h : a + 1 = b) : a = b - 1 := by
  subst h
  rfl

theorem vecPop_int {m : MemoryState} {w : IntWidth} {s : Bool} {p : PtrVal}
    {vm : VecModel} {aid : AllocId} {a : Allocation}
    (h : VecAtV2 m true w s p vm aid a) :
    ∃ v m', execCoreCallOpWithMemOutcome m (.vec .pop)
      [(.ref .mut (.vec (.int w s)), .ptr p)] (.option (.int w s)) =
        .ok v m' ∧
      checkValV2 v (.option (.int w s)) = true ∧
      VecStepV2 m m' w s p vm aid (vm.len.toNat - 1) := by
  rw [exec_vec]
  change ∃ v m', CoreCallOutcome.ofExcept (evalVecPop m (.int w s)
    (.option (.int w s)) p) = _ ∧ _
  unfold evalVecPop
  rw [h.read, layout_int]
  dsimp only
  have hO : ∀ v, optionOfV2 (.int w s) (.option (.int w s)) v =
      .ok (.optionVal v) := fun v => by
    unfold optionOfV2
    dsimp only
    rw [tyBeq, iteT true rfl]
  cases hZ : Nat.beq vm.len.toNat 0 with
  | true =>
    refine ⟨.optionVal none, m, ?_, rfl, ?_⟩
    · rw [iteT true rfl, hO]
      rfl
    · have hS := step_same h
      rw [Nat.eq_of_beq_eq_true hZ] at hS
      rw [Nat.eq_of_beq_eq_true hZ]
      exact hS
  | false =>
    have hPos : 0 < vm.len.toNat := Nat.pos_of_ne_zero (beq_ne hZ)
    have hLt : vm.len.toNat - 1 < vm.len.toNat := Nat.sub_lt hPos Nat.one_pos
    let ⟨x, hX, hChk⟩ := h.buf.readElem s hLt
    have hLen := ofNat_pred (x := vm.len) 1
    have hB : IntBufV2 m true w vm.ptr vm.cap
        (UInt64.ofNat (vm.len.toNat - 1)) :=
      h.buf.truncate (by rw [hLen]; exact Nat.sub_le _ _)
    let ⟨m', hW, hStep⟩ := step_finish h
      (v := { vm with len := UInt64.ofNat (vm.len.toNat - 1) })
      (fun _ _ hF _ => hF) (fun hF => hF) h.elem hB h.ne
    dsimp only at hStep
    rw [hLen] at hStep
    refine ⟨.optionVal (some x), m', ?_, ?_, hStep⟩
    · rw [iteF false rfl, hX, hW]
      dsimp only
      rw [hO]
      rfl
    · exact checkValV2_option_iff.mpr (.inr ⟨x, rfl, hChk⟩)

/-- The step that `Vec::remove` and `Vec::swap_remove` take. -/
theorem evalVecRemove_int {m : MemoryState} {w : IntWidth} {s : Bool}
    {p : PtrVal} {vm : VecModel} {aid : AllocId} {a : Allocation}
    (h : VecAtV2 m true w s p vm aid a) (i : UInt64) (swap : Bool) :
    evalVecRemoveOutcome m (.int w s) p i swap = .panicked ∨
    ∃ v m', evalVecRemoveOutcome m (.int w s) p i swap = .ok v m' ∧
      checkValV2 v (.int w s) = true ∧
      VecStepV2 m m' w s p vm aid (vm.len.toNat - 1) := by
  unfold evalVecRemoveOutcome
  rw [h.read, layout_int]
  dsimp only
  cases hC : Nat.blt i.toNat vm.len.toNat with
  | false => exact .inl rfl
  | true =>
    have hLt : i.toNat < vm.len.toNat := Nat.le_of_ble_eq_true hC
    -- The elements from `src` on move to index `i`.
    have hSrc : ∃ src, (if swap = true then vm.len.toNat - 1
        else i.toNat + 1) = src ∧ i.toNat ≤ src ∧ src ≤ vm.len.toNat := by
      cases swap with
      | true => exact ⟨_, rfl, Nat.le_sub_one_of_lt hLt, Nat.sub_le _ _⟩
      | false => exact ⟨_, rfl, Nat.le_succ _, hLt⟩
    let ⟨src, hS, hI, hE⟩ := hSrc
    have hTail := Nat.add_sub_of_le hE
    let ⟨x, hX, hChk⟩ := h.buf.readElem s hLt
    let ⟨moved, hT, hTLen, hTInit⟩ := h.buf.readElems (Nat.le_of_eq hTail)
    have hLen := ofNat_pred (x := vm.len) 1
    let ⟨m1, hW1, hB1, hFr1, _, hF1⟩ := h.buf.writeElems
      (len' := UInt64.ofNat (vm.len.toNat - 1)) hTLen hTInit
      (Nat.le_of_lt hLt)
      (Nat.le_trans (Nat.add_le_add_right hI _)
        (Nat.le_trans (Nat.le_of_eq hTail) h.buf.len_le))
      (.inr (by rw [hLen]; exact Nat.sub_le _ _))
      (fun hCap => by
        rw [hLen]
        exact Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.sub_le _ _)
          (Nat.le_trans h.buf.len_le (Nat.le_of_eq hCap))))
    let ⟨m', hW, hStep⟩ := step_finish h
      (v := { vm with len := UInt64.ofNat (vm.len.toNat - 1) })
      hFr1 hF1 h.elem hB1 h.ne
    dsimp only at hStep
    rw [hLen] at hStep
    refine .inr ⟨x, m', ?_, hChk, hStep⟩
    rw [iteF (!true) rfl, hS, hX, hT]
    dsimp only
    rw [hW1]
    dsimp only
    rw [hW]

theorem vecRemove_int {m : MemoryState} {w : IntWidth} {s : Bool} {p : PtrVal}
    {vm : VecModel} {aid : AllocId} {a : Allocation}
    (h : VecAtV2 m true w s p vm aid a) (i : ScalarVal) :
    execCoreCallOpWithMemOutcome m (.vec .remove)
      [(.ref .mut (.vec (.int w s)), .ptr p),
       (.int .isize false, .scalar i)] (.int w s) = .panicked ∨
    ∃ v m', execCoreCallOpWithMemOutcome m (.vec .remove)
      [(.ref .mut (.vec (.int w s)), .ptr p),
       (.int .isize false, .scalar i)] (.int w s) = .ok v m' ∧
      checkValV2 v (.int w s) = true ∧
      VecStepV2 m m' w s p vm aid (vm.len.toNat - 1) := by
  rw [exec_vec]
  have hEx : execVecOpOutcome m .remove
      [(.ref .mut (.vec (.int w s)), .ptr p),
       (.int .isize false, .scalar i)] (.int w s) =
      evalVecRemoveOutcome m (.int w s) p (UInt64.ofNat i.bits.toNat)
        false := by
    change (if (!MirTy.beq (.int w s) (.int w s)) = true
      then CoreCallOutcome.fault .unsupported else _) = _
    rw [tyBeq, iteF (!true) rfl]
  rw [hEx]
  exact evalVecRemove_int h _ false

theorem vecSwapRemove_int {m : MemoryState} {w : IntWidth} {s : Bool}
    {p : PtrVal} {vm : VecModel} {aid : AllocId} {a : Allocation}
    (h : VecAtV2 m true w s p vm aid a) (i : ScalarVal) :
    execCoreCallOpWithMemOutcome m (.vec .swapRemove)
      [(.ref .mut (.vec (.int w s)), .ptr p),
       (.int .isize false, .scalar i)] (.int w s) = .panicked ∨
    ∃ v m', execCoreCallOpWithMemOutcome m (.vec .swapRemove)
      [(.ref .mut (.vec (.int w s)), .ptr p),
       (.int .isize false, .scalar i)] (.int w s) = .ok v m' ∧
      checkValV2 v (.int w s) = true ∧
      VecStepV2 m m' w s p vm aid (vm.len.toNat - 1) := by
  rw [exec_vec]
  have hEx : execVecOpOutcome m .swapRemove
      [(.ref .mut (.vec (.int w s)), .ptr p),
       (.int .isize false, .scalar i)] (.int w s) =
      evalVecRemoveOutcome m (.int w s) p (UInt64.ofNat i.bits.toNat)
        true := by
    change (if (!MirTy.beq (.int w s) (.int w s)) = true
      then CoreCallOutcome.fault .unsupported else _) = _
    rw [tyBeq, iteF (!true) rfl]
  rw [hEx]
  exact evalVecRemove_int h _ true

/-! ## `Vec::insert` -/

/-- A grown buffer is not the allocation of the handle. -/
theorem grown_ne {m m1 : MemoryState} {w : IntWidth} {s : Bool} {p : PtrVal}
    {vm v1 : VecModel} {aid : AllocId} {a : Allocation} {n : Nat}
    (h : VecAtV2 m true w s p vm aid a) (hF : FreshV2 m)
    (hG : GrownV2 m m1 w vm v1 n) : v1.ptr.allocId ≠ some aid := by
  cases hG.moved with
  | inl hE => rw [hE.2]; exact h.ne
  | inr hN =>
    intro hE
    rw [hN] at hE
    injection hE with hE
    have hLt := hF aid a h.acc.find
    rw [hE] at hLt
    exact Nat.lt_irrefl _ hLt

/-- After the buffer of the `Vec` at `p` has grown to at least `idx + n`
elements, write `n` elements at `idx` and set the length to `idx + n`. -/
theorem grow_write {m m1 : MemoryState} {w : IntWidth} {s : Bool} {p : PtrVal}
    {vm v1 : VecModel} {aid : AllocId} {a : Allocation} {idx n k : Nat}
    (h : VecAtV2 m true w s p vm aid a) (hF : FreshV2 m)
    (hG : GrownV2 m m1 w vm v1 k) (hk : idx + n = k)
    (hIdx : idx ≤ vm.len.toNat) (hn : k ≠ 0) {bs : List AllocByte}
    (hBs : bs.length = n * w.byteSize) (hInit : isSliceAllInit bs = true) :
    ∃ m2 m', writeBufBytesV2 m1 (intLayout w) v1.ptr idx bs = .ok m2 ∧
      writeVecToRef m2 p { v1 with len := UInt64.ofNat k } = .ok m' ∧
      VecStepV2 m m' w s p vm aid k := by
  subst hk
  have hNew : (UInt64.ofNat (idx + n)).toNat = idx + n :=
    ofNat_toNat (Nat.lt_of_le_of_lt hG.cap v1.cap.toBitVec.isLt)
  let ⟨m2, hW, hB2, hFr2, _, hF2⟩ := hG.buf.writeElems
    (len' := UInt64.ofNat (idx + n)) hBs hInit (by rw [hG.len]; exact hIdx)
    hG.cap (.inl (Nat.le_of_eq hNew))
    (fun h0 => by
      have hCap := hG.cap
      rw [h0] at hCap
      exact absurd (Nat.eq_zero_of_le_zero hCap) hn)
  have hFr : FramedV2 (fun id => some id = vm.ptr.allocId) m m2 := by
    intro id b hb hNot
    refine hFr2 id b (hG.framed id b hb (fun hE => hNot hE.1)) (fun hId => ?_)
    cases hG.moved with
    | inl hEq => rw [hEq.2] at hId; exact hNot hId
    | inr hNb =>
      rw [hNb] at hId
      injection hId with hId
      have hLt := hF id b hb
      rw [hId] at hLt
      exact Nat.lt_irrefl _ hLt
  let ⟨m', hW', hStep⟩ := step_finish h
    (v := { v1 with len := UInt64.ofNat (idx + n) })
    hFr (fun _ => hF2 hG.fresh) (hG.elem.trans h.elem) hB2
    (grown_ne (v1 := v1) h hF hG)
  dsimp only at hStep
  rw [hNew] at hStep
  exact ⟨m2, m', hW, hW', hStep⟩

theorem evalVecInsert_int {m : MemoryState} {w : IntWidth} {s : Bool}
    {p : PtrVal} {vm : VecModel} {aid : AllocId} {a : Allocation}
    (h : VecAtV2 m true w s p vm aid a) (hF : FreshV2 m) (i : UInt64)
    {v : Val} (hV : checkValV2 v (.int w s) = true) :
    evalVecInsertOutcome m (.int w s) p i v = .panicked ∨
    ∃ m', evalVecInsertOutcome m (.int w s) p i v = .ok .unit m' ∧
      VecStepV2 m m' w s p vm aid (vm.len.toNat + 1) := by
  let ⟨vb, hEnc, hVLen, hVInit⟩ := encode_int hV
  unfold evalVecInsertOutcome
  rw [hV, iteF (!true) rfl, h.read, layout_int, hEnc]
  dsimp only
  cases hC : Nat.ble i.toNat vm.len.toNat with
  | false => exact .inl rfl
  | true =>
    rw [iteF (!true) rfl]
    have hLe : i.toNat ≤ vm.len.toNat := Nat.le_of_ble_eq_true hC
    have hSum : i.toNat + (1 + (vm.len.toNat - i.toNat)) =
        vm.len.toNat + 1 := by
      rw [Nat.add_left_comm, Nat.add_sub_of_le hLe, Nat.add_comm]
    cases ensure_int (n := vm.len.toNat + 1) hF h.buf (Nat.le_succ _) with
    | inl hN => rw [hN]; exact .inl rfl
    | inr hS =>
      let ⟨m1, v1, hE, hG⟩ := hS
      let ⟨tail, hT, hTLen, hTInit⟩ := hG.buf.readElems (idx := i.toNat)
        (count := v1.len.toNat - i.toNat)
        (by rw [hG.len]; exact Nat.le_of_eq (Nat.add_sub_of_le hLe))
      have hBs : (vb ++ tail).length =
          (1 + (vm.len.toNat - i.toNat)) * w.byteSize := by
        rw [List.length_append, hVLen, hTLen, hG.len, Nat.add_mul, Nat.one_mul]
      let ⟨m2, m', hW, hW', hStep⟩ := grow_write h hF hG hSum hLe
        (Nat.succ_ne_zero _) hBs
        (Anneal.Stdlib.Mem.isSliceAllInit_append hVInit hTInit)
      refine .inr ⟨m', ?_, hStep⟩
      rw [hE]
      dsimp only
      rw [hT]
      dsimp only
      rw [hW]
      dsimp only
      rw [hW']
      rfl

theorem vecInsert_int {m : MemoryState} {w : IntWidth} {s : Bool} {p : PtrVal}
    {vm : VecModel} {aid : AllocId} {a : Allocation}
    (h : VecAtV2 m true w s p vm aid a) (hF : FreshV2 m) (i : ScalarVal)
    {v : Val} (hV : checkValV2 v (.int w s) = true) :
    execCoreCallOpWithMemOutcome m (.vec .insert)
      [(.ref .mut (.vec (.int w s)), .ptr p), (.int .isize false, .scalar i),
       (.int w s, v)] .unit = .panicked ∨
    ∃ m', execCoreCallOpWithMemOutcome m (.vec .insert)
      [(.ref .mut (.vec (.int w s)), .ptr p), (.int .isize false, .scalar i),
       (.int w s, v)] .unit = .ok .unit m' ∧
      VecStepV2 m m' w s p vm aid (vm.len.toNat + 1) := by
  rw [exec_vec]
  have hEx : execVecOpOutcome m .insert
      [(.ref .mut (.vec (.int w s)), .ptr p), (.int .isize false, .scalar i),
       (.int w s, v)] .unit =
      evalVecInsertOutcome m (.int w s) p (UInt64.ofNat i.bits.toNat) v := by
    change (if (!MirTy.beq .unit .unit || !MirTy.beq (.int w s) (.int w s)) =
      true then CoreCallOutcome.fault .unsupported else _) = _
    rw [tyBeq, tyBeq, iteF (!true || !true) rfl]
  rw [hEx]
  exact evalVecInsert_int h hF _ hV

/-! ## Operations that make a new `Vec` -/

/-- `v` is a new `Vec` of `n` integers in `m'`: if it has a buffer, that is a
new allocation, and `m'` keeps every allocation of `m`. -/
structure NewVecV2 (m m' : MemoryState) (w : IntWidth) (v : Val) (n : Nat) :
    Prop where
  shape : ∃ p cap len, v = .vec p cap len ∧ IntBufV2 m' true w p cap len ∧
    len.toNat = n ∧ ∀ b, p.allocId = some b → m.nextAllocId ≤ b
  fresh : FreshV2 m → FreshV2 m'
  framed : FramedV2 (fun _ => False) m m'

theorem dangling_buf (m : MemoryState) (w : IntWidth) :
    IntBufV2 m true w (danglingAligned (intLayout w).alignLog2) 0 0 := by
  refine .empty rfl rfl rfl ?_
  unfold zeroCapPtrValidInMem danglingAligned
  cases w <;> rfl

theorem exactVec_empty (m : MemoryState) (w : IntWidth) {n : Nat}
    (hZ : Nat.beq (n * w.byteSize) 0 = true) :
    NewVecV2 m m w (exactVecV2 (intLayout w)
      (danglingAligned (intLayout w).alignLog2) n) n := by
  have hn : n = 0 := by
    cases n with
    | zero => rfl
    | succ k =>
      exact absurd (Nat.eq_of_beq_eq_true hZ)
        (mul_size_ne w (Nat.succ_ne_zero k))
  subst hn
  refine ⟨⟨_, 0, 0, ?_, dangling_buf m w, rfl, fun b hb => by cases hb⟩,
    fun hF => hF, fun _ _ hF _ => hF⟩
  unfold exactVecV2
  rw [Nat.zero_mul]
  rfl

/-- Filling a new buffer of `n` integers with their bytes. -/
theorem exactVec_new {m : MemoryState} {w : IntWidth} {n : Nat}
    (hF : FreshV2 m) (hS : n * w.byteSize < isizeMaxBytes)
    (hZ : Nat.beq (n * w.byteSize) 0 = false) {bs : List AllocByte}
    (hBs : bs.length = n * w.byteSize) (hInit : isSliceAllInit bs = true) :
    ∃ m', writeBufBytesV2
        (allocMem m (n * w.byteSize) (intLayout w).alignLog2) (intLayout w)
        ⟨some m.nextAllocId, 0, .isize⟩ 0 bs = .ok m' ∧
      NewVecV2 m m' w (exactVecV2 (intLayout w)
        ⟨some m.nextAllocId, 0, .isize⟩ n) n := by
  have hn : n ≠ 0 := fun h0 => by rw [h0, Nat.zero_mul] at hZ; cases hZ
  let ⟨m', hW, hB⟩ := intBuf_new hF hS hn (Nat.le_refl n) hZ hBs hInit
  let ⟨_, hFr, hFresh, _, _⟩ := writeBytes_inv hW
  refine ⟨m', ?_, ⟨_, _, _, ?_, hB, ofNat_toNat (count_lt w hS), ?_⟩,
    fun hF0 => hFresh (allocMem_fresh hF0), ?_⟩
  · cases bs with
    | nil =>
      rw [← hBs] at hZ
      cases hZ
    | cons b bs0 =>
      unfold writeBufBytesV2
      rw [Nat.zero_mul]
      exact hW
  · unfold exactVecV2
    rw [intSize, hZ]
    rfl
  · intro b hb
    injection hb with hb
    exact Nat.le_of_eq hb
  · intro id a hA hNot
    refine hFr id a (allocMem_framed id a hA hNot) (fun hE => ?_)
    rw [hE] at hA
    exact Nat.lt_irrefl _ (hF _ a hA)

/-- Cloning the first `count` integers of a buffer into a new one. -/
theorem cloneBuf_int {m : MemoryState} {w : IntWidth} (s copies : Bool)
    {f : MemoryState → Val → Except FaultKind (Val × MemoryState)}
    {ptr : PtrVal} {count : Nat} (hF : FreshV2 m)
    (hS : count * w.byteSize < isizeMaxBytes)
    (hRead : ∀ m1, FramedV2 (fun _ => False) m m1 →
      ∃ bs, readBufBytesV2 m1 (intLayout w) ptr 0 count = .ok bs ∧
        bs.length = count * w.byteSize ∧ isSliceAllInit bs = true) :
    ∃ p m', cloneBufV2 copies f m (.int w s) (intLayout w) ptr count =
        .ok (p, m') ∧
      NewVecV2 m m' w (exactVecV2 (intLayout w) p count) count := by
  unfold cloneBufV2
  rw [intSize]
  cases hZ : Nat.beq (count * w.byteSize) 0 with
  | true => exact ⟨_, m, rfl, exactVec_empty m w hZ⟩
  | false =>
    rw [iteF false rfl, allocHeapBuffer_eq]
    let ⟨bs, hR, hLen, hInit⟩ := hRead _ (allocMem_framed (m := m)
      (size := count * w.byteSize) (al := (intLayout w).alignLog2))
    let ⟨m', hW, hNew⟩ := exactVec_new hF hS hZ hLen hInit
    refine ⟨_, m', ?_, hNew⟩
    dsimp only
    rw [iteT (clonesBytesV2 copies (.int w s)) rfl, hR]
    dsimp only
    rw [hW]

theorem sliceToVec_int {m : MemoryState} {w : IntWidth} {s copies : Bool}
    {p : PtrVal} {len : UInt64} (hF : FreshV2 m)
    (h : refValidInMem m .shared (.slice (.int w s)) (.slicePtr p len) =
      .ok ()) :
    ∃ v m', evalSliceToVec m (.int w s) copies p len = .ok (v, m') ∧
      NewVecV2 m m' w v len.toNat := by
  have hS := intSlice_of_valid h
  let ⟨q, m', hC, hNew⟩ := cloneBuf_int s copies
    (f := fun m' v' => cloneValV2 copies m' (.int w s) v') hF hS.size_lt
    (fun m1 hFr => hS.readElems hFr)
  refine ⟨_, m', ?_, hNew⟩
  unfold evalSliceToVec
  rw [h, layout_int]
  dsimp only
  rw [hC, iteF (!isOwnedDataTyV2 (.int w s)) rfl]

theorem vecFromSlice_int {m : MemoryState} {w : IntWidth} {s copies : Bool}
    {p : PtrVal} {len : UInt64} (hF : FreshV2 m)
    (h : refValidInMem m .shared (.slice (.int w s)) (.slicePtr p len) =
      .ok ()) :
    ∃ v m', execCoreCallOpWithMemOutcome m
      (.vec (.fromSlice (.int w s) copies))
      [(.ref .shared (.slice (.int w s)), .slicePtr p len)] (.vec (.int w s)) =
        .ok v m' ∧ NewVecV2 m m' w v len.toNat := by
  let ⟨v, m', hE, hNew⟩ := sliceToVec_int (copies := copies) hF h
  refine ⟨v, m', ?_, hNew⟩
  rw [exec_vec]
  change (if (!MirTy.beq (.int w s) (.int w s) ||
      !MirTy.beq (.vec (.int w s)) (.vec (.int w s))) = true
    then CoreCallOutcome.fault .unsupported
    else CoreCallOutcome.ofExcept
      (evalSliceToVec m (.int w s) copies p len)) = _
  rw [tyBeq, tyBeq, iteF (!true || !true) rfl, hE]
  rfl

/-- How a `Vec` is cloned. Unfolding `cloneValV2` instead would generate a
splitter for each of its cases. -/
theorem cloneVal_vec (copies : Bool) (m : MemoryState) (elem : MirTy)
    (ptr : PtrVal) (cap len : UInt64) :
    cloneValV2 copies m (.vec elem) (.vec ptr cap len) =
      match layoutOfTyV2 elem with
      | none => .error .unsupported
      | some lay =>
        match cloneBufV2 copies (fun m' v' => cloneValV2 copies m' elem v') m
            elem lay ptr len.toNat with
        | .error k => .error k
        | .ok (p, m1) => .ok (exactVecV2 lay p len.toNat, m1) :=
  rfl

/-- `Vec::clone`. -/
theorem vecClone_int {m : MemoryState} {w : IntWidth} {s copies : Bool}
    {p : PtrVal} {vm : VecModel} {aid : AllocId} {a : Allocation}
    (h : VecAtV2 m false w s p vm aid a) (hF : FreshV2 m) :
    ∃ v m', execCoreCallOpWithMemOutcome m
      (.structural (.clone (.vec (.int w s)) copies))
      [(.ref .shared (.vec (.int w s)), .ptr p)] (.vec (.int w s)) =
        .ok v m' ∧ NewVecV2 m m' w v vm.len.toNat := by
  have hS : vm.len.toNat * w.byteSize < isizeMaxBytes :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h.buf.len_le) h.buf.size_lt
  let ⟨q, m', hC, hNew⟩ := cloneBuf_int s copies
    (f := fun m' v' => cloneValV2 copies m' (.int w s) v') hF hS
    (fun m1 hFr => (h.buf.framed hFr (fun _ _ hN => hN)).readElems
      (Nat.le_of_eq (Nat.zero_add _)))
  refine ⟨_, m', ?_, hNew⟩
  change (if (!MirTy.beq (.vec (.int w s)) (.vec (.int w s)) ||
      !MirTy.beq (.vec (.int w s)) (.vec (.int w s))) = true
    then CoreCallOutcome.fault .unsupported
    else CoreCallOutcome.ofExcept
      (evalStructuralClone m (.vec (.int w s)) copies p)) = _
  rw [tyBeq, iteF (!true || !true) rfl]
  unfold evalStructuralClone readOwnedRefV2
  rw [iteF (isUnsizedTy _ || !isOwnedDataTyV2 _) rfl, h.refValid, h.id]
  dsimp only
  rw [h.load]
  dsimp only
  rw [cloneVal_vec, layout_int]
  dsimp only
  rw [hC]
  rfl

/-! ## `vec![x; n]` -/

theorem cloneVals_same {f : MemoryState → Val → Except FaultKind
      (Val × MemoryState)} {m : MemoryState} (hf : ∀ v, f m v = .ok (v, m)) :
    ∀ vs, cloneValsV2 f m vs = .ok (vs, m)
  | [] => rfl
  | v :: vs => by
    unfold cloneValsV2
    rw [hf v]
    dsimp only
    rw [cloneVals_same hf vs]

theorem encodeVals_int {w : IntWidth} {s : Bool} :
    ∀ {vs : List Val}, (∀ v, v ∈ vs → checkValV2 v (.int w s) = true) →
      ∃ bs, encodeValListWith (encodeValV2 profileV2TargetEndian (.int w s))
          vs = .ok bs ∧
        bs.length = vs.length * w.byteSize ∧ isSliceAllInit bs = true
  | [], _ => ⟨[], rfl, (Nat.zero_mul _).symm, rfl⟩
  | v :: vs, h => by
    let ⟨b, hB, hBL, hBI⟩ := encode_int (h v (.head _))
    let ⟨bs, hE, hL, hI⟩ := encodeVals_int (vs := vs)
      (fun x hx => h x (.tail _ hx))
    refine ⟨b ++ bs, ?_, ?_, Anneal.Stdlib.Mem.isSliceAllInit_append hBI hI⟩
    · unfold encodeValListWith
      rw [hB, hE]
    · rw [List.length_append, hBL, hL, List.length_cons, Nat.succ_mul,
        Nat.add_comm]

theorem mem_replicate {x v : Val} : ∀ {n : Nat}, x ∈ List.replicate n v → x = v
  | 0, h => by cases h
  | n + 1, h => by
    cases h with
    | head _ => rfl
    | tail _ h' => exact mem_replicate h'

theorem mem_append {α : Type} {x : α} {B : List α} :
    ∀ {A : List α}, x ∈ A ++ B → x ∈ A ∨ x ∈ B
  | [], h => .inr h
  | a :: A, h => by
    cases h with
    | head _ => exact .inl (.head _)
    | tail _ h' =>
      cases mem_append h' with
      | inl hA => exact .inl (.tail _ hA)
      | inr hB => exact .inr hB

/-- Zero bytes in place of `bs` are as good, if only the number of bytes and
that they have values matter. -/
theorem zeroFill_init {bs : List AllocByte} {n : Nat} (b : Bool)
    (hL : bs.length = n) (hI : isSliceAllInit bs = true) :
    (if b then List.replicate n (AllocByte.init 0 none) else bs).length = n ∧
      isSliceAllInit
        (if b then List.replicate n (AllocByte.init 0 none) else bs) = true := by
  have hZ : ∀ k, isSliceAllInit
      (List.replicate k (AllocByte.init 0 none)) = true := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact ih
  cases b with
  | false => exact ⟨hL, hI⟩
  | true => exact ⟨List.length_replicate, hZ n⟩

theorem vecFromElem_int {m : MemoryState} {w : IntWidth}
    {s copies zeroes : Bool} {v : Val} (hF : FreshV2 m)
    (hV : checkValV2 v (.int w s) = true) (n : ScalarVal) :
    execCoreCallOpWithMemOutcome m (.vec (.fromElem (.int w s) copies zeroes))
      [(.int w s, v), (.int .isize false, .scalar n)] (.vec (.int w s)) =
        .panicked ∨
    ∃ r m', execCoreCallOpWithMemOutcome m
      (.vec (.fromElem (.int w s) copies zeroes))
      [(.int w s, v), (.int .isize false, .scalar n)] (.vec (.int w s)) =
        .ok r m' ∧ NewVecV2 m m' w r (UInt64.ofNat n.bits.toNat).toNat := by
  rw [exec_vec]
  have hEx : execVecOpOutcome m (.fromElem (.int w s) copies zeroes)
      [(.int w s, v), (.int .isize false, .scalar n)] (.vec (.int w s)) =
      evalVecFromElemOutcome m (.int w s) copies zeroes v
        (UInt64.ofNat n.bits.toNat) := by
    change (if (!MirTy.beq (.int w s) (.int w s) ||
        !MirTy.beq (.vec (.int w s)) (.vec (.int w s))) = true
      then CoreCallOutcome.fault .unsupported else _) = _
    rw [tyBeq, tyBeq, iteF (!true || !true) rfl]
  rw [hEx]
  unfold evalVecFromElemOutcome
  rw [hV, iteF (!isOwnedDataTyV2 (.int w s) || !true) rfl, layout_int]
  dsimp only
  rw [intSize]
  cases hB : Nat.blt ((UInt64.ofNat n.bits.toNat).toNat * w.byteSize)
      isizeMaxBytes with
  | false => exact .inl rfl
  | true =>
    have hS := Nat.le_of_ble_eq_true hB
    rw [iteF (!true) rfl]
    cases h0 : Nat.beq (UInt64.ofNat n.bits.toNat).toNat 0 with
    | true =>
      have hNew := exactVec_empty m w (n := 0) (by rw [Nat.zero_mul]; rfl)
      refine .inr ⟨exactVecV2 (intLayout w)
        (danglingAligned (intLayout w).alignLog2) 0, m, ?_, ?_⟩
      · rw [iteT true rfl]
        rfl
      · rw [Nat.eq_of_beq_eq_true h0]
        exact hNew
    | false =>
      have hZ : Nat.beq ((UInt64.ofNat n.bits.toNat).toNat * w.byteSize) 0 =
          false := natBeq_false (mul_size_ne w (beq_ne h0))
      rw [iteF false rfl, hZ, iteF false rfl, allocHeapBuffer_eq]
      dsimp only
      rw [cloneVals_same (fun _ => rfl)]
      dsimp only
      let ⟨bs, hE, hL, hI⟩ := encodeVals_int (w := w) (s := s)
        (vs := List.replicate ((UInt64.ofNat n.bits.toNat).toNat - 1) v ++ [v])
        (fun x hx => by
          cases mem_append hx with
          | inl hA => rw [mem_replicate hA]; exact hV
          | inr hB =>
            cases hB with
            | head _ => exact hV
            | tail _ hN => cases hN)
      rw [List.length_append, List.length_replicate, List.length_cons,
        List.length_nil, Nat.zero_add,
        Nat.sub_add_cancel (Nat.pos_of_ne_zero (beq_ne h0))] at hL
      let ⟨hL', hI'⟩ := zeroFill_init (zeroes && isZeroBytesV2 bs) hL hI
      let ⟨m', hW, hNew⟩ := exactVec_new hF hS hZ hL' hI'
      refine .inr ⟨_, m', ?_, hNew⟩
      rw [hE]
      dsimp only
      rw [hW]

/-! ## `&v[range]` and `&mut v[range]` -/

/-- A checked range `lo..hi` of a slice of `len` elements. -/
abbrev boundsOk (len : Nat) (o : Option (Nat × Nat)) : Prop :=
  ∀ lo hi, o = some (lo, hi) → lo ≤ hi ∧ hi ≤ len

theorem bounds_checked {lo hi len : Nat} :
    boundsOk len (if (Nat.ble lo hi && Nat.ble hi len) = true
      then some (lo, hi) else none) := by
  intro a b h
  cases h1 : Nat.ble lo hi with
  | false => rw [h1] at h; cases h
  | true =>
    cases h2 : Nat.ble hi len with
    | false => rw [h1, h2] at h; cases h
    | true =>
      rw [h1, h2] at h
      cases h
      exact ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2⟩

/-- The bounds of `lo..hi`. -/
theorem bounds_range (len : Nat) (lo hi : UInt64) :
    ∃ o, sliceRangeBoundsV2 len (.range (.int .isize false)) (.range lo hi) =
      .ok o ∧ boundsOk len o :=
  ⟨_, rfl, bounds_checked⟩

/-- The bounds of `lo..`. -/
theorem bounds_rangeFrom (len : Nat) (lo : UInt64) :
    ∃ o, sliceRangeBoundsV2 len (.rangeFrom (.int .isize false))
      (.rangeFrom lo) = .ok o ∧ boundsOk len o :=
  ⟨_, rfl, bounds_checked⟩

/-- The bounds of `..hi`. -/
theorem bounds_rangeTo (len : Nat) (hi : UInt64) :
    ∃ o, sliceRangeBoundsV2 len (.rangeTo (.int .isize false)) (.rangeTo hi) =
      .ok o ∧ boundsOk len o :=
  ⟨_, rfl, bounds_checked⟩

theorem vecIndexRange_int {m : MemoryState} {r : Mutability} {w : IntWidth}
    {s : Bool} {p : PtrVal} {vm : VecModel} {aid : AllocId} {a : Allocation}
    {rangeTy : MirTy} {range : Val}
    (h : VecAtV2 m (Mutability.beq r .mut) w s p vm aid a)
    (hR : ∃ o, sliceRangeBoundsV2 vm.len.toNat rangeTy range = .ok o ∧
      boundsOk vm.len.toNat o) :
    execCoreCallOpWithMemOutcome m (.vec (.indexRange r))
      [(.ref r (.vec (.int w s)), .ptr p), (rangeTy, range)]
      (.ref r (.slice (.int w s))) = .panicked ∨
    ∃ q n, execCoreCallOpWithMemOutcome m (.vec (.indexRange r))
      [(.ref r (.vec (.int w s)), .ptr p), (rangeTy, range)]
      (.ref r (.slice (.int w s))) = .ok (.slicePtr q n) m ∧
      refValidInMem m r (.slice (.int w s)) (.slicePtr q n) = .ok () ∧
      q.width = .isize := by
  rw [exec_vec]
  have hEx : execVecOpOutcome m (.indexRange r)
      [(.ref r (.vec (.int w s)), .ptr p), (rangeTy, range)]
      (.ref r (.slice (.int w s))) =
      evalVecIndexRangeOutcome m r (.int w s) p rangeTy range := by
    change (if (!Mutability.beq r r || !MirTy.beq (.ref r (.slice (.int w s)))
        (.ref r (.slice (.int w s)))) = true
      then CoreCallOutcome.fault .unsupported else _) = _
    rw [tyBeq, show Mutability.beq r r = true from by cases r <;> rfl,
      iteF (!true || !true) rfl]
  rw [hEx]
  unfold evalVecIndexRangeOutcome
  rw [h.read, layout_int]
  dsimp only
  let ⟨o, hO, hOk⟩ := hR
  rw [hO]
  cases o with
  | none => exact .inl rfl
  | some b =>
    cases b with
    | mk lo hi =>
      let ⟨hLe, hLen⟩ := hOk lo hi rfl
      let ⟨q, hQ, hV, hW⟩ := h.buf.slice s (lo := lo) (n := hi - lo)
        (by rw [Nat.add_sub_of_le hLe]; exact hLen)
      refine .inr ⟨q, _, ?_, hV, hW⟩
      dsimp only
      rw [hQ]
      dsimp only
      rw [hV]

/-! ## `core::mem::take` of a `Vec` -/

/-- A `Vec` of integers passes the check of returned and stored values. -/
theorem refsValid_vec {m : MemoryState} {w : IntWidth} (s : Bool) {p : PtrVal}
    {cap len : UInt64} (h : IntBufV2 m true w p cap len) :
    refsValidInMem m (.vec (.int w s)) (.vec p cap len) = true := by
  have hV : ownedValidInMem m true (.vec (.int w s)) (.vec p cap len) = .ok () :=
    valid_of_walk (vecWalk_ok s (vis := []) h (fun _ _ => rfl))
  have loans : keyBufferLoansV2 m (.vec (.int w s)) (.vec p cap len) = .ok [] := rfl
  rw [refsValidInMem, hV, loans]

/-- The heap buffer reachable through a reference to a `Vec`. -/
theorem spans_ref_vec {m : MemoryState} {r : Mutability} {isMut : Bool}
    {w : IntWidth} {s : Bool} {p : PtrVal} {vm : VecModel} {aid : AllocId}
    {a : Allocation} (h : VecAtV2 m isMut w s p vm aid a) :
    nestedOwnedAccessSpans m (.ref r (.vec (.int w s))) (.ptr p) =
      ownedBufAccessSpansWithMut (Mutability.beq r .mut) (.int w s) vm.ptr
        vm.cap := by
  change (match layoutOfTyV2 (.vec (.int w s)), p.allocId with
    | some lay, some aid =>
      match findAllocation aid m.allocations with
      | none => []
      | some a =>
        match decodeValV2 profileV2TargetEndian (.vec (.int w s))
            ((a.bytes.drop p.offsetBytes.toNat).take lay.size) with
        | .ok (some d) =>
          nestedOwnedSpansAtV2 m (m.allocations.length + 1) true
            (true && Mutability.beq r .mut) (.vec (.int w s)) d
        | _ => []
    | _, _ => []) = _
  rw [layout_vec, h.id]
  dsimp only
  rw [h.acc.find]
  dsimp only
  rw [h.decode]
  rfl

/-- The span of a reference to a `Vec` handle. -/
theorem refSpan_vec {r : Mutability} {w : IntWidth} {s : Bool} {p : PtrVal}
    {aid : AllocId} (h : p.allocId = some aid) :
    refAccessSpans (.ref r (.vec (.int w s))) (.ptr p) =
      [(Mutability.beq r .mut, aid, p.offsetBytes.toNat, 24)] := by
  cases p
  cases h
  rfl

/-- The span of a slice of integers. -/
theorem refSpan_slice {r : Mutability} {w : IntWidth} {s : Bool} {p : PtrVal}
    {n : UInt64} {aid : AllocId} (h : p.allocId = some aid) :
    refAccessSpans (.ref r (.slice (.int w s))) (.slicePtr p n) =
      [(Mutability.beq r .mut, aid, p.offsetBytes.toNat,
        n.toNat * w.byteSize)] := by
  cases p
  cases h
  cases w <;> rfl

theorem spanBuf_disjoint {b : Bool} {w : IntWidth} {s : Bool} {p : PtrVal}
    {cap : UInt64} {aid off n : Nat} (hN : p.allocId ≠ some aid) :
    spansPairwiseDisjoint
      (ownedBufAccessSpansWithMut b (.int w s) p cap ++
        [(true, aid, off, n)]) = true := by
  unfold ownedBufAccessSpansWithMut
  rw [layout_int]
  cases hP : p.allocId with
  | none => rfl
  | some c =>
    dsimp only
    cases hZ : Nat.beq (cap.toNat * (intLayout w).size) 0 with
    | true => rfl
    | false =>
      have hNe : Nat.beq c aid = false :=
        natBeq_false (fun hE => hN (by rw [hP, hE]))
      rw [iteF false rfl]
      have hD : spanDisjoint (b, c, p.offsetBytes.toNat,
          cap.toNat * (intLayout w).size) (true, aid, off, n) = true :=
        stepT (by rw [hNe]; exact Bool.or_true _) rfl
      change (spanDisjoint (b, c, p.offsetBytes.toNat, _) (true, aid, off, n) &&
        true && true) = true
      rw [hD]
      rfl

theorem vecTake_int {m : MemoryState} {w : IntWidth} {s : Bool} {p : PtrVal}
    {vm : VecModel} {aid : AllocId} {a : Allocation}
    (h : VecAtV2 m true w s p vm aid a) :
    ∃ m', execCoreCallOpWithMemOutcome m (.vec (.memTake (.vec (.int w s))))
      [(.ref .mut (.vec (.int w s)), .ptr p)] (.vec (.int w s)) =
        .ok (.vec vm.ptr vm.cap vm.len) m' ∧
      IntBufV2 m' true w vm.ptr vm.cap vm.len ∧
      VecStepV2 m m' w s p vm aid 0 := by
  have hB := dangling_buf m w
  let ⟨m', a', hW, hAt, hFr, _, hFresh⟩ := h.store (v := ⟨.int w s,
      danglingAligned (intLayout w).alignLog2, 0, 0⟩) rfl rfl hB
    (fun hE => by cases hE)
  refine ⟨m', ?_, h.buf.framed hFr (fun b hb hE => h.ne (by rw [hb, hE])),
    ⟨⟨_, a', hAt, rfl⟩, hFresh,
      fun id b hF hNot => hFr id b hF (fun hE => hNot (.inl hE))⟩⟩
  rw [exec_vec]
  have hEx : execVecOpOutcome m (.memTake (.vec (.int w s)))
      [(.ref .mut (.vec (.int w s)), .ptr p)] (.vec (.int w s)) =
      CoreCallOutcome.ofExcept (evalMemTake m (.vec (.int w s)) p) := by
    change (if (!MirTy.beq (.vec (.int w s)) (.vec (.int w s)) ||
        !MirTy.beq (.vec (.int w s)) (.vec (.int w s))) = true
      then CoreCallOutcome.fault .unsupported else _) = _
    rw [tyBeq, iteF (!true || !true) rfl]
  have hNew : defaultOwnedValV2 (.vec (.int w s)) =
      .ok (.vec (danglingAligned (intLayout w).alignLog2) 0 0) := by
    change evalVecNew (.int w s) = _
    unfold evalVecNew
    rw [iteF (!isOwnedDataTyV2 (.int w s)) rfl, layout_int]
  rw [hEx]
  unfold evalMemTake
  rw [hNew]
  dsimp only
  unfold execMemReplace
  rw [iteF _ (show (!(isSizedNoRefV2Ty (.vec (.int w s)) ||
      isOwnedDataTyV2 (.vec (.int w s))) ||
      !checkValV2 (.vec (danglingAligned (intLayout w).alignLog2) 0 0)
        (.vec (.int w s))) = false from rfl),
    refsValid_vec s hB, iteF (!true) rfl, h.refValid (r := .mut), layout_vec,
    h.id]
  dsimp only
  rw [h.acc.find]
  dsimp only
  rw [h.acc.live, h.acc.mutOk rfl,
    iteF (!true || (Nat.blt 0 24 && !Mutability.beq .mut .mut)) rfl, h.load]
  dsimp only
  have hSp : spansPairwiseDisjoint
      (valueAccessSpansList m [.ref .mut (.vec (.int w s)), .vec (.int w s)]
        [.ptr p, .vec (danglingAligned (intLayout w).alignLog2) 0 0]) =
      true := by
    have hE : valueAccessSpansList m
        [.ref .mut (.vec (.int w s)), .vec (.int w s)]
        [.ptr p, .vec (danglingAligned (intLayout w).alignLog2) 0 0] =
        ownedBufAccessSpansWithMut true (.int w s) vm.ptr vm.cap ++
          [(true, aid, p.offsetBytes.toNat, 24)] := by
      change (nestedOwnedAccessSpans m (.ref .mut (.vec (.int w s))) (.ptr p) ++
        []) ++ (refAccessSpans (.ref .mut (.vec (.int w s))) (.ptr p) ++
          (ownedBufAccessSpans (.int w s)
            (danglingAligned (intLayout w).alignLog2) 0 ++ [])) = _
      rw [spans_ref_vec h, refSpan_vec h.id, List.append_nil]
      unfold ownedBufAccessSpans ownedBufAccessSpansWithMut danglingAligned
      rw [layout_int]
      rfl
    rw [hE]
    exact spanBuf_disjoint h.ne
  rw [hSp, iteF (!true) rfl]
  unfold writeVecToRef at hW
  rw [h.id] at hW
  dsimp only [VecModel.toVal] at hW
  rw [hW]
  rfl

/-- The access spans of an owned `Vec` of integers do not overlap. -/
theorem spans_vec {m : MemoryState} (w : IntWidth) (s : Bool) (p : PtrVal)
    (cap len : UInt64) :
    spansPairwiseDisjoint (valueAccessSpans m (.vec (.int w s))
      (.vec p cap len)) = true := by
  change spansPairwiseDisjoint
    (ownedBufAccessSpansWithMut true (.int w s) p cap) = true
  unfold ownedBufAccessSpansWithMut
  rw [layout_int]
  cases p.allocId with
  | none => rfl
  | some c =>
    dsimp only
    cases Nat.beq (cap.toNat * (intLayout w).size) 0 <;> rfl

/-! ## `Vec::extend` from a slice -/

/-- The bytes of a slice as `Vec::extend` checks them. -/
theorem sliceBuf_valid {m : MemoryState} {w : IntWidth} {s : Bool}
    {p : PtrVal} {len : UInt64} (hW : p.width = .isize)
    (h : refValidInMem m .shared (.slice (.int w s)) (.slicePtr p len) =
      .ok ()) :
    heapBufValidInMem m false (.int w s) p len len = .ok () := by
  rw [refValidInMem_slice_int_eq, layout_int] at h
  let ⟨_, h⟩ := of_err_ite h
  dsimp only at h
  cases hC : sliceFromRawPartsCheck m (Mutability.beq .shared .mut)
      (intLayout w).size (intLayout w).alignLog2 p len with
  | error k => rw [hC] at h; cases h
  | ok v =>
    unfold sliceFromRawPartsCheck at hC
    dsimp only at hC
    cases hR : sliceRefRawCheck m (Mutability.beq .shared .mut)
        (intLayout w).size (intLayout w).alignLog2 p len with
    | error k => rw [hR] at hC; cases hC
    | ok oa =>
      rw [hR] at hC
      unfold sliceRefRawCheck at hR
      dsimp only at hR
      let ⟨hS, hR⟩ := of_err_ite hR
      unfold heapBufValidInMem
      rw [hW, layout_int]
      dsimp only
      rw [intSize_beq]
      refine stepF rfl (stepF (by
        rw [ble_of_le (Nat.le_refl len.toNat)]; rfl) (stepF hS
        (stepF rfl ?_)))
      cases hP : p.allocId with
      | none =>
        rw [hP] at hR
        dsimp only at hR
        let ⟨hG, hR⟩ := of_err_ite hR
        let ⟨hAl, _⟩ := of_err_ite hR
        let ⟨hZ, hE⟩ := or_false_of hG
        have h0 : len.toNat = 0 := by
          cases hL : Nat.beq len.toNat 0 with
          | true => exact Nat.eq_of_beq_eq_true hL
          | false =>
            have hPos := Nat.pos_of_ne_zero (mul_size_ne w (beq_ne hL))
            rw [intSize, show Nat.blt 0 (len.toNat * w.byteSize) = true from
              ble_of_le hPos] at hE
            cases hE
        rw [h0]
        refine stepT rfl ?_
        unfold zeroCapPtrValidInMem
        rw [hP]
        dsimp only
        exact stepF (by rw [hZ, hAl]; rfl) rfl
      | some aid =>
        rw [hP] at hR
        dsimp only at hR
        cases hF : findAllocation aid m.allocations with
        | none => rw [hF] at hR; cases hR
        | some a =>
          rw [hF] at hR
          dsimp only at hR
          let ⟨hG, hR⟩ := of_err_ite hR
          let ⟨_, hR⟩ := of_err_ite hR
          injection hR with hR
          subst hR
          dsimp only at hC
          let ⟨hI, _⟩ := of_err_ite hC
          cases hL : Nat.beq len.toNat 0 with
          | true =>
            rw [iteT true rfl]
            unfold zeroCapPtrValidInMem
            rw [hP]
            dsimp only
            rw [hF]
            dsimp only
            rw [Nat.eq_of_beq_eq_true hL, Nat.zero_mul] at hG
            exact stepF hG rfl
          | false =>
            rw [iteF false rfl]
            dsimp only
            rw [hF]
            dsimp only
            exact stepF hG (stepF rfl (stepT rfl (stepF hI rfl)))

/-- The step that `Vec::extend_from_slice` takes. -/
theorem evalVecExtend_int {m : MemoryState} {w : IntWidth} {s : Bool}
    {p : PtrVal} {vm : VecModel} {aid : AllocId} {a : Allocation}
    (h : VecAtV2 m true w s p vm aid a) (hF : FreshV2 m) {sp : PtrVal}
    {sn : UInt64} (hSW : sp.width = .isize)
    (hS : refValidInMem m .shared (.slice (.int w s)) (.slicePtr sp sn) =
      .ok ())
    (hD : ∀ b, sp.allocId = some b → vm.ptr.allocId = some b →
      vm.cap.toNat ≠ 0 → sn.toNat = 0) :
    evalVecExtendFromSliceOutcome m (.int w s) p sp sn = .panicked ∨
    ∃ m', evalVecExtendFromSliceOutcome m (.int w s) p sp sn = .ok .unit m' ∧
      VecStepV2 m m' w s p vm aid (vm.len.toNat + sn.toNat) := by
  unfold evalVecExtendFromSliceOutcome appendVecElementsV2
  rw [iteF false rfl, iteF (!isSupportedV2DataTy (.int w s)) rfl, h.read,
    sliceBuf_valid hSW hS, layout_int]
  dsimp only
  cases hC : Nat.blt (vm.len.toNat + sn.toNat) (Nat.pow 2 64) with
  | false => exact .inl rfl
  | true =>
    rw [iteF (!true) rfl]
    cases ensure_int (n := vm.len.toNat + sn.toNat) hF h.buf
        (Nat.le_add_right _ _) with
    | inl hN => rw [hN]; exact .inl rfl
    | inr hSome =>
      let ⟨m1, v1, hE, hG⟩ := hSome
      rw [hE]
      dsimp only
      rw [intSize, hG.len]
      cases h0 : Nat.beq (sn.toNat * w.byteSize) 0 with
      | true =>
        have hn : sn.toNat = 0 := by
          cases hZ : Nat.beq sn.toNat 0 with
          | true => exact Nat.eq_of_beq_eq_true hZ
          | false =>
            exact absurd (Nat.eq_of_beq_eq_true h0) (mul_size_ne w (beq_ne hZ))
        have hNew : (UInt64.ofNat (vm.len.toNat + sn.toNat)).toNat =
            vm.len.toNat + sn.toNat :=
          ofNat_toNat (Nat.le_of_ble_eq_true hC)
        have hB2 : IntBufV2 m1 true w v1.ptr v1.cap
            (UInt64.ofNat (vm.len.toNat + sn.toNat)) :=
          hG.buf.truncate (by rw [hNew, hG.len, hn]; exact Nat.le_refl _)
        let ⟨m', hW', hStep⟩ := step_finish h
          (v := { v1 with len := UInt64.ofNat (vm.len.toNat + sn.toNat) })
          (fun id b hb hNot => hG.framed id b hb (fun hE => hNot hE.1))
          (fun _ => hG.fresh) (hG.elem.trans h.elem) hB2
          (grown_ne (v1 := v1) h hF hG)
        dsimp only at hStep
        rw [hNew] at hStep
        refine .inr ⟨m', ?_, hStep⟩
        rw [iteT true rfl]
        dsimp only
        rw [iteT true rfl]
        dsimp only
        rw [hW']
        rfl
      | false =>
        have hn : sn.toNat ≠ 0 := fun hE0 => by
          rw [hE0, Nat.zero_mul] at h0
          cases h0
        let ⟨bs, hRd, hBs, hInit⟩ := (intSlice_of_valid hS).readElems (m1 := m)
          (fun _ _ hA _ => hA)
        let ⟨m2, m', hW, hW', hStep⟩ := grow_write h hF hG rfl
          (Nat.le_refl _) (fun hE0 => hn (Nat.eq_zero_of_add_eq_zero_left hE0))
          hBs hInit
        refine .inr ⟨m', ?_, hStep⟩
        unfold readBufBytesV2 at hRd
        rw [intSize, h0, iteF false rfl, Nat.zero_mul, Nat.add_zero] at hRd
        cases hSp : sp.allocId with
        | none => rw [hSp] at hRd; cases hRd
        | some sid =>
          rw [hSp] at hRd
          dsimp only at hRd
          have hFound : ∃ b, findAllocation sid m.allocations = some b := by
            unfold readBytes at hRd
            dsimp only at hRd
            cases hFs : findAllocation sid m.allocations with
            | none => rw [hFs] at hRd; cases hRd
            | some b => exact ⟨b, rfl⟩
          let ⟨sb, hSb⟩ := hFound
          have hSame : SameAt m m1 sid := sameAt_of_framed hG.framed hSb
            (fun hNe => hn (hD sid hSp hNe.1.symm hNe.2))
          rw [iteF false rfl]
          dsimp only
          rw [readBytes_congr (place := ⟨sid, _⟩) hSame, hRd]
          dsimp only
          cases bs with
          | nil =>
            rw [← hBs] at h0
            cases h0
          | cons b0 bs0 =>
            unfold writeBufBytesV2 at hW
            rw [intSize] at hW
            cases hDst : v1.ptr.allocId with
            | none => rw [hDst] at hW; cases hW
            | some did =>
              rw [hDst] at hW
              dsimp only at hW
              have hNe : Nat.beq sid did = false := by
                refine natBeq_false (fun hEq => ?_)
                subst hEq
                cases hG.moved with
                | inl hOld =>
                  rw [hOld.2] at hDst
                  exact hn (hD sid hSp hDst (fun hZ => by
                    have hLe := hOld.1
                    rw [hZ] at hLe
                    exact hn (Nat.eq_zero_of_add_eq_zero_left
                      (Nat.eq_zero_of_le_zero hLe))))
                | inr hNewId =>
                  rw [hDst] at hNewId
                  injection hNewId with hNewId
                  have hLt := hF sid sb hSb
                  rw [hNewId] at hLt
                  exact Nat.lt_irrefl _ hLt
              dsimp only
              rw [iteF false rfl,
                iteF _ (show (Nat.beq sid did && Nat.blt _ _ &&
                  Nat.blt _ _) = false from by rw [hNe]; rfl), hW]
              dsimp only
              rw [hW']
              rfl

theorem vecExtend_int {m : MemoryState} {w : IntWidth} {s : Bool} {p : PtrVal}
    {vm : VecModel} {aid : AllocId} {a : Allocation}
    (h : VecAtV2 m true w s p vm aid a) (hF : FreshV2 m) {sp : PtrVal}
    {sn : UInt64} (hSW : sp.width = .isize)
    (hS : refValidInMem m .shared (.slice (.int w s)) (.slicePtr sp sn) =
      .ok ())
    (hD : ∀ b, sp.allocId = some b → vm.ptr.allocId = some b →
      vm.cap.toNat ≠ 0 → sn.toNat = 0) :
    execCoreCallOpWithMemOutcome m .vecExtendFromSlice
      [(.ref .mut (.vec (.int w s)), .ptr p),
       (.ref .shared (.slice (.int w s)), .slicePtr sp sn)] .unit =
        .panicked ∨
    ∃ m', execCoreCallOpWithMemOutcome m .vecExtendFromSlice
      [(.ref .mut (.vec (.int w s)), .ptr p),
       (.ref .shared (.slice (.int w s)), .slicePtr sp sn)] .unit =
        .ok .unit m' ∧
      VecStepV2 m m' w s p vm aid (vm.len.toNat + sn.toNat) := by
  have hEx : execCoreCallOpWithMemOutcome m .vecExtendFromSlice
      [(.ref .mut (.vec (.int w s)), .ptr p),
       (.ref .shared (.slice (.int w s)), .slicePtr sp sn)] .unit =
      evalVecExtendFromSliceOutcome m (.int w s) p sp sn := by
    have hA : execAllocCoreCallOutcome m .vecExtendFromSlice
        [(.ref .mut (.vec (.int w s)), .ptr p),
         (.ref .shared (.slice (.int w s)), .slicePtr sp sn)] .unit =
        some (evalVecExtendFromSliceOutcome m (.int w s) p sp sn) := by
      change (if (!MirTy.beq .unit .unit || !MirTy.beq (.int w s) (.int w s)) =
        true then some (CoreCallOutcome.fault .unsupported) else _) = _
      rw [tyBeq, tyBeq, iteF (!true || !true) rfl]
    unfold execCoreCallOpWithMemOutcome
    rw [hA]
  rw [hEx]
  exact evalVecExtend_int h hF hSW hS hD

/-- Arguments whose accesses do not overlap: the elements of the slice are not
in the buffer of the `Vec`. -/
theorem extend_disjoint {m : MemoryState} {w : IntWidth} {s : Bool}
    {p : PtrVal} {vm : VecModel} {aid : AllocId} {a : Allocation}
    (h : VecAtV2 m true w s p vm aid a) {sp : PtrVal} {sn : UInt64}
    (hS : refValidInMem m .shared (.slice (.int w s)) (.slicePtr sp sn) =
      .ok ())
    (hD : spansPairwiseDisjoint (valueAccessSpansList m
      [.ref .mut (.vec (.int w s)), .ref .shared (.slice (.int w s))]
      [.ptr p, .slicePtr sp sn]) = true)
    (b : AllocId) (hSp : sp.allocId = some b) (hVp : vm.ptr.allocId = some b)
    (hCap : vm.cap.toNat ≠ 0) : sn.toNat = 0 := by
  cases intSlice_of_valid hS with
  | empty hLen => exact hLen
  | alloc hLen _ hId hAcc _ =>
    refine False.elim ?_
    have hE : valueAccessSpansList m
        [.ref .mut (.vec (.int w s)), .ref .shared (.slice (.int w s))]
        [.ptr p, .slicePtr sp sn] =
        ownedBufAccessSpansWithMut true (.int w s) vm.ptr vm.cap ++
          [(true, aid, p.offsetBytes.toNat, 24),
           (false, b, sp.offsetBytes.toNat, sn.toNat * w.byteSize)] := by
      change (nestedOwnedAccessSpans m (.ref .mut (.vec (.int w s))) (.ptr p) ++
        []) ++ (refAccessSpans (.ref .mut (.vec (.int w s))) (.ptr p) ++
          (refAccessSpans (.ref .shared (.slice (.int w s)))
            (.slicePtr sp sn) ++ [])) = _
      rw [spans_ref_vec h, refSpan_vec h.id, refSpan_slice hSp,
        List.append_nil]
      rfl
    rw [hE] at hD
    unfold ownedBufAccessSpansWithMut at hD
    rw [layout_int, hVp] at hD
    dsimp only at hD
    have hBuf := h.buf
    cases hBuf with
    | empty hC _ _ _ => exact hCap hC
    | alloc hC _ _ _ hBId hOff hBAcc hBytes _ _ =>
      rw [hVp] at hBId
      injection hBId with hBId
      subst hBId
      rw [hSp] at hId
      injection hId with hId
      subst hId
      have hSame := hAcc.find.symm.trans hBAcc.find
      injection hSame with hSame
      subst hSame
      have hBd := hAcc.bounds
      rw [hBytes] at hBd
      have hPos := Nat.pos_of_ne_zero (mul_size_ne w hLen)
      rw [intSize, natBeq_false (mul_size_ne w hC), iteF false rfl, hOff] at hD
      have hD1 : (spanDisjoint (true, _, 0, vm.cap.toNat * w.byteSize)
          (true, aid, p.offsetBytes.toNat, 24) &&
        (spanDisjoint (true, _, 0, vm.cap.toNat * w.byteSize)
          (false, _, sp.offsetBytes.toNat, sn.toNat * w.byteSize) &&
          true)) = true := Anneal.InitLemmas.bool_and_left hD
      have hD2 := Anneal.InitLemmas.bool_and_left
        (Anneal.InitLemmas.bool_and_right hD1)
      unfold spanDisjoint at hD2
      dsimp only at hD2
      rw [natBeq_false (mul_size_ne w hC),
        natBeq_false (mul_size_ne w hLen), Anneal.InitLemmas.nat_beq_refl,
        iteF (!(true || false) || false || false || !true) rfl,
        Nat.zero_add] at hD2
      cases (Anneal.InitLemmas.bool_or_eq_true_iff _ _).mp hD2 with
      | inl hL =>
        have hL' := Nat.le_of_ble_eq_true hL
        exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hPos)
          (Nat.le_trans hBd hL'))
      | inr hR =>
        have hR' := Nat.le_of_ble_eq_true hR
        exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hPos
          (Nat.le_trans (Nat.le_add_left _ _) hR'))

/-! ## `Vec::extend` from another `Vec` -/

/-- The span of a buffer that has memory. -/
theorem bufSpan {b : Bool} {w : IntWidth} {s : Bool} {p : PtrVal}
    {cap : UInt64} {c : AllocId} (hP : p.allocId = some c)
    (hC : cap.toNat ≠ 0) :
    ownedBufAccessSpansWithMut b (.int w s) p cap =
      [(b, c, p.offsetBytes.toNat, cap.toNat * w.byteSize)] := by
  unfold ownedBufAccessSpansWithMut
  rw [layout_int, hP]
  dsimp only
  rw [intSize, natBeq_false (mul_size_ne w hC), iteF false rfl]

/-- Arguments whose accesses do not overlap: the two `Vec`s do not share a
buffer. -/
theorem extendVec_disjoint {m : MemoryState} {w : IntWidth} {s : Bool}
    {p q : PtrVal} {vm vn : VecModel} {aid bid : AllocId} {a b : Allocation}
    (h : VecAtV2 m true w s p vm aid a) (hN : VecAtV2 m false w s q vn bid b)
    (hD : spansPairwiseDisjoint (valueAccessSpansList m
      [.ref .mut (.vec (.int w s)), .ref .shared (.vec (.int w s))]
      [.ptr p, .ptr q]) = true)
    (c : AllocId) (hQ : vn.ptr.allocId = some c)
    (hP : vm.ptr.allocId = some c) (hCap : vm.cap.toNat ≠ 0) :
    vn.len.toNat = 0 := by
  cases hN.buf with
  | empty _ hLen _ _ => exact hLen
  | alloc hC _ _ _ _ hOff _ _ _ _ =>
    refine False.elim ?_
    have hE : valueAccessSpansList m
        [.ref .mut (.vec (.int w s)), .ref .shared (.vec (.int w s))]
        [.ptr p, .ptr q] =
        [(true, c, vm.ptr.offsetBytes.toNat, vm.cap.toNat * w.byteSize),
         (false, c, vn.ptr.offsetBytes.toNat, vn.cap.toNat * w.byteSize),
         (true, aid, p.offsetBytes.toNat, 24),
         (false, bid, q.offsetBytes.toNat, 24)] := by
      change (nestedOwnedAccessSpans m (.ref .mut (.vec (.int w s))) (.ptr p) ++
        (nestedOwnedAccessSpans m (.ref .shared (.vec (.int w s))) (.ptr q) ++
          [])) ++ (refAccessSpans (.ref .mut (.vec (.int w s))) (.ptr p) ++
          (refAccessSpans (.ref .shared (.vec (.int w s))) (.ptr q) ++ [])) = _
      rw [spans_ref_vec h, spans_ref_vec hN, refSpan_vec h.id,
        refSpan_vec hN.id, bufSpan hP hCap, bufSpan hQ hC]
      rfl
    have hOff' : vm.ptr.offsetBytes.toNat = 0 := by
      cases h.buf with
      | empty hC0 _ _ _ => exact absurd hC0 hCap
      | alloc _ _ _ _ _ hOff _ _ _ _ => exact hOff
    rw [hE, hOff, hOff'] at hD
    have hD1 := Anneal.InitLemmas.bool_and_left
      (Anneal.InitLemmas.bool_and_left hD)
    unfold spanDisjoint at hD1
    dsimp only at hD1
    rw [natBeq_false (mul_size_ne w hCap), natBeq_false (mul_size_ne w hC),
      Anneal.InitLemmas.nat_beq_refl,
      iteF (!(true || false) || false || false || !true) rfl,
      Nat.zero_add, Nat.zero_add] at hD1
    cases (Anneal.InitLemmas.bool_or_eq_true_iff _ _).mp hD1 with
    | inl hL =>
      exact mul_size_ne w hCap (Nat.eq_zero_of_le_zero
        (Nat.le_of_ble_eq_true hL))
    | inr hR =>
      exact mul_size_ne w hC (Nat.eq_zero_of_le_zero
        (Nat.le_of_ble_eq_true hR))

theorem vecExtendVec_int {m : MemoryState} {w : IntWidth} {s : Bool}
    {p q : PtrVal} {vm vn : VecModel} {aid bid : AllocId} {a b : Allocation}
    (h : VecAtV2 m true w s p vm aid a) (hF : FreshV2 m)
    (hN : VecAtV2 m false w s q vn bid b)
    (hD : spansPairwiseDisjoint (valueAccessSpansList m
      [.ref .mut (.vec (.int w s)), .ref .shared (.vec (.int w s))]
      [.ptr p, .ptr q]) = true) :
    execCoreCallOpWithMemOutcome m (.vec .extendVec)
      [(.ref .mut (.vec (.int w s)), .ptr p),
       (.ref .shared (.vec (.int w s)), .ptr q)] .unit = .panicked ∨
    ∃ m', execCoreCallOpWithMemOutcome m (.vec .extendVec)
      [(.ref .mut (.vec (.int w s)), .ptr p),
       (.ref .shared (.vec (.int w s)), .ptr q)] .unit = .ok .unit m' ∧
      VecStepV2 m m' w s p vm aid (vm.len.toNat + vn.len.toNat) := by
  rw [exec_vec]
  have hEx : execVecOpOutcome m .extendVec
      [(.ref .mut (.vec (.int w s)), .ptr p),
       (.ref .shared (.vec (.int w s)), .ptr q)] .unit =
      evalVecExtendVecOutcome m (.int w s) p q := by
    change (if (!MirTy.beq .unit .unit || !MirTy.beq (.int w s) (.int w s)) =
      true then CoreCallOutcome.fault .unsupported else _) = _
    rw [tyBeq, tyBeq, iteF (!true || !true) rfl]
  rw [hEx]
  unfold evalVecExtendVecOutcome
  dsimp only
  rw [hD, iteF (!true) rfl, hN.read]
  exact evalVecExtend_int h hF hN.buf.width (hN.buf.whole (r := .shared) s)
    (extendVec_disjoint h hN hD)

/-! ## `Box<Vec<_>>` -/

/-- `bp` is the buffer of a `Box` that holds a `Vec` of integers with the
handle `vm`: a whole allocation `ba` with id `bid`, other than the buffer of
the `Vec`. -/
structure BoxVecV2 (m : MemoryState) (isMut : Bool) (w : IntWidth) (s : Bool)
    (bp : PtrVal) (vm : VecModel) (bid : AllocId) (ba : Allocation) :
    Prop where
  id : bp.allocId = some bid
  off : bp.offsetBytes.toNat = 0
  width : bp.width = .isize
  acc : AccV2 m isMut bid 0 24 3 ba
  size : ba.bytes.length = 24
  align : ba.alignLog2 = 3
  decode : decodeValV2 profileV2TargetEndian (.vec (.int w s)) ba.bytes =
    .ok (some (.vec vm.ptr vm.cap vm.len))
  buf : IntBufV2 m isMut w vm.ptr vm.cap vm.len
  ne : vm.ptr.allocId ≠ some bid

theorem take_all {L : List AllocByte} {n : Nat} (h : L.length = n) :
    (L.drop 0).take n = L := by
  have hT := list_take_append_len L [] n h
  rw [List.append_nil] at hT
  exact hT

/-- The content of the box is the `Vec`. -/
theorem BoxVecV2.elems {m : MemoryState} {isMut : Bool} {w : IntWidth}
    {s : Bool} {bp : PtrVal} {vm : VecModel} {bid : AllocId} {ba : Allocation}
    (h : BoxVecV2 m isMut w s bp vm bid ba) :
    heapElemsOfV2 m (.vec (.int w s)) bp 1 =
      .ok [.vec vm.ptr vm.cap vm.len] := by
  unfold heapElemsOfV2
  rw [layout_vec, h.id]
  dsimp only
  rw [h.acc.find, h.off]
  dsimp only
  unfold decodeElemsV2
  rw [take_all h.size, h.decode]
  rfl

theorem BoxVecV2.framed {W : AllocId → Prop} {m m' : MemoryState}
    {isMut : Bool} {w : IntWidth} {s : Bool} {bp : PtrVal} {vm : VecModel}
    {bid : AllocId} {ba : Allocation} (h : BoxVecV2 m isMut w s bp vm bid ba)
    (hFr : FramedV2 W m m') (hA : ¬ W bid)
    (hB : ∀ b, vm.ptr.allocId = some b → ¬ W b) :
    BoxVecV2 m' isMut w s bp vm bid ba :=
  ⟨h.id, h.off, h.width,
    h.acc.frame (sameAt_of_framed hFr h.acc.find hA), h.size, h.align,
    h.decode, h.buf.framed hFr hB, h.ne⟩

theorem contains_or {x b : AllocId} {vis : List AllocId}
    (h : allocIdListContains x (b :: vis) = false) :
    x ≠ b ∧ allocIdListContains x vis = false := by
  unfold allocIdListContains at h
  let ⟨h1, h2⟩ := or_false_of h
  refine ⟨fun hE => ?_, h2⟩
  rw [hE, Anneal.InitLemmas.nat_beq_refl] at h1
  cases h1

/-- A box that holds a `Vec` of integers, from the walk over its value. -/
theorem boxWalk_inv {m : MemoryState} {isMut : Bool} {k : Nat} {w : IntWidth}
    {s : Bool} {vis vis' : List AllocId} {bp : PtrVal}
    (h : recOwnedWalkV2 m isMut (recOwnedValidAtV2 m isMut (k + 1)) none vis
      (.box (.vec (.int w s))) (.boxPtr bp none) = .ok vis') :
    ∃ vm bid ba, BoxVecV2 m isMut w s bp vm bid ba := by
  change recEnterBufV2 m isMut (recOwnedValidAtV2 m isMut (k + 1)) vis
    (.vec (.int w s)) bp 1 1 = _ at h
  unfold recEnterBufV2 at h
  dsimp only at h
  cases hP : bp.allocId with
  | none =>
    rw [hP] at h
    dsimp only at h
    cases hO : ownedHeapBufValidInMem m isMut (.vec (.int w s)) bp 1 1 with
    | error e => rw [hO] at h; cases h
    | ok u =>
      unfold ownedHeapBufValidInMem at hO
      cases hH : heapBufValidInMem m isMut (.vec (.int w s)) bp 1 1 with
      | error e => rw [hH] at hO; cases hO
      | ok u' =>
        rw [hH, layout_vec, hP] at hO
        cases hO
  | some bid =>
    rw [hP] at h
    dsimp only at h
    cases hV : allocIdListContains bid vis with
    | true => rw [hV] at h; cases h
    | false =>
      rw [hV, iteF false rfl] at h
      dsimp only at h
      cases hO : ownedHeapBufValidInMem m isMut (.vec (.int w s)) bp 1 1 with
      | error e => rw [hO] at h; cases h
      | ok u =>
        rw [hO] at h
        unfold ownedHeapBufValidInMem at hO
        cases hH : heapBufValidInMem m isMut (.vec (.int w s)) bp 1 1 with
        | error e => rw [hH] at hO; cases hO
        | ok u' =>
          rw [hH, layout_vec, hP] at hO
          unfold heapBufValidInMem at hH
          let ⟨hW, hH⟩ := of_err_ite hH
          rw [layout_vec, hP] at hH
          dsimp only at hH hO h
          rw [iteF (Nat.beq 24 0 || Nat.beq (UInt64.toNat 1) 0) rfl] at hO
          rw [iteF (!Nat.beq 24 0 && !Nat.ble (UInt64.toNat 1)
              (UInt64.toNat 1)) rfl,
            iteF (!Nat.blt (UInt64.toNat 1 * 24) isizeMaxBytes) rfl,
            iteF (Nat.beq 24 0) rfl, iteF (Nat.beq (UInt64.toNat 1) 0) rfl]
            at hH
          cases hF : findAllocation bid m.allocations with
          | none => rw [hF] at hH; cases hH
          | some ba =>
            rw [hF] at hH hO
            dsimp only at hH hO
            let ⟨hG, hH⟩ := of_err_ite hH
            let ⟨hM, _⟩ := of_err_ite hH
            let ⟨hOw, _⟩ := of_err_ite hO
            let ⟨hOw1, hAl⟩ := or_false_of hOw
            let ⟨hOff, hSz⟩ := or_false_of hOw1
            let ⟨hG1, hAln⟩ := or_false_of hG
            let ⟨hLv, hBd⟩ := or_false_of hG1
            have hOff' := Nat.eq_of_beq_eq_true (not_false_true hOff)
            have hSz' : ba.bytes.length = 24 :=
              Nat.eq_of_beq_eq_true (not_false_true hSz)
            rw [iteF (!tyHasHeapHandleV2 (.vec (.int w s))) rfl] at h
            cases hEl : heapElemsOfV2 m (.vec (.int w s)) bp
                (UInt64.toNat 1) with
            | error e => rw [hEl] at h; cases h
            | ok vs =>
              rw [hEl] at h
              dsimp only at h
              unfold heapElemsOfV2 at hEl
              rw [layout_vec, hP] at hEl
              dsimp only at hEl
              rw [hF, hOff'] at hEl
              dsimp only at hEl
              change (match decodeValV2 profileV2TargetEndian
                  (.vec (.int w s)) ((ba.bytes.drop 0).take 24) with
                | .ok (some v) => (Except.ok [v] : Except FaultKind (List Val))
                | .ok none => .error .undefined
                | .error k => .error k) = _ at hEl
              rw [take_all hSz'] at hEl
              cases hD : decodeValV2 profileV2TargetEndian (.vec (.int w s))
                  ba.bytes with
              | error e => rw [hD] at hEl; cases hEl
              | ok o =>
                cases o with
                | none => rw [hD] at hEl; cases hEl
                | some v =>
                  rw [hD] at hEl
                  cases hEl
                  unfold recAllValsV2 at h
                  cases hR : recOwnedValidAtV2 m isMut (k + 1) (bid :: vis)
                      (.vec (.int w s)) v with
                  | error e => rw [hR] at h; cases h
                  | ok vis2 =>
                    cases v with
                    | vec ip ic il =>
                      let ⟨_, hBuf, hN, _⟩ := vecWalk_inv
                        (heapRec := recOwnedValidAtV2 m isMut k) hR
                      refine ⟨⟨.int w s, ip, ic, il⟩, bid, ba, hP, hOff',
                        intWidth_eq (not_false_true hW),
                        ⟨hF, not_false_true hLv, fun hMut => ?_, ?_, ?_⟩,
                        hSz', Nat.eq_of_beq_eq_true (not_false_true hAl), hD,
                        hBuf, fun hE => (contains_or (hN bid hE)).1 rfl⟩
                      · rw [hMut] at hM
                        exact mut_eq (not_false_true hM)
                      · rw [hSz']
                        exact Nat.le_refl 24
                      · rw [← hOff']
                        exact not_false_true hAln
                    | _ => cases hR

/-- The converse of `boxWalk_inv` for a box that is not in memory. -/
theorem boxWalk_ok {m : MemoryState} {k : Nat} {w : IntWidth} {s : Bool}
    {bp : PtrVal} {vm : VecModel} {bid : AllocId} {ba : Allocation}
    (h : BoxVecV2 m true w s bp vm bid ba) :
    ∃ vis', recOwnedWalkV2 m true (recOwnedValidAtV2 m true (k + 1)) none []
      (.box (.vec (.int w s))) (.boxPtr bp none) = .ok vis' := by
  have hHeap : heapBufValidInMem m true (.vec (.int w s)) bp 1 1 = .ok () := by
    unfold heapBufValidInMem
    rw [h.width, layout_vec, h.id]
    dsimp only
    rw [h.acc.find]
    dsimp only
    refine stepF rfl (stepF rfl (stepF rfl (stepF rfl (stepF rfl
      (stepF ?_ (stepF ?_ (stepF rfl ?_)))))))
    · rw [h.off, h.acc.live, h.acc.aligned]
      unfold isInBounds
      rw [h.size]
      rfl
    · rw [h.acc.mutOk rfl]
      rfl
    · unfold sliceElemsValidV2
      rw [h.off]
      change (match decodeValV2 profileV2TargetEndian (.vec (.int w s))
          (((ba.bytes.drop 0).take 24).take 24) with
        | .ok (some _) => sliceElemsValidV2 _ _ _ _
        | .ok none => Except.error FaultKind.undefined
        | .error k => Except.error k) = _
      rw [list_take_take_le _ _ _ (Nat.le_refl 24), take_all h.size, h.decode]
      rfl
  have hOwned : ownedHeapBufValidInMem m true (.vec (.int w s)) bp 1 1 =
      .ok () := by
    unfold ownedHeapBufValidInMem
    rw [hHeap, layout_vec, h.id]
    dsimp only
    rw [h.acc.find]
    dsimp only
    refine stepF rfl (stepF ?_ rfl)
    rw [h.off, h.size, h.align]
    rfl
  have hW := vecWalk_ok s (vis := [bid]) (heapRec := recOwnedValidAtV2 m true k)
    h.buf (fun b hb => contains_ne (fun hE => h.ne (by rw [hb, hE])))
  refine ⟨visEnter vm.ptr [bid], ?_⟩
  change recEnterBufV2 m true (recOwnedValidAtV2 m true (k + 1)) []
    (.vec (.int w s)) bp 1 1 = _
  unfold recEnterBufV2
  rw [h.id]
  dsimp only
  rw [iteF (allocIdListContains bid []) rfl]
  dsimp only
  rw [hOwned]
  dsimp only
  rw [iteF (!tyHasHeapHandleV2 (.vec (.int w s))) rfl]
  rw [show heapElemsOfV2 m (.vec (.int w s)) bp (UInt64.toNat 1) =
    .ok [.vec vm.ptr vm.cap vm.len] from h.elems]
  dsimp only
  unfold recAllValsV2
  rw [show recOwnedValidAtV2 m true (k + 1) [bid] (.vec (.int w s))
    (.vec vm.ptr vm.cap vm.len) = .ok (visEnter vm.ptr [bid]) from hW]
  rfl

/-- A box that holds a `Vec` of integers, read through a reference. -/
theorem boxVec_of_refValid {m : MemoryState} {w : IntWidth} {s : Bool}
    {p : PtrVal}
    (h : refValidInMem m .shared (.box (.vec (.int w s))) (.ptr p) = .ok ()) :
    ∃ bp vm bid ba,
      readOwnedRefV2 m (.box (.vec (.int w s))) p = .ok (.boxPtr bp none) ∧
      BoxVecV2 m false w s bp vm bid ba := by
  have hR := h
  rw [refValidInMem_ptr_eq m .shared _ p rfl rfl] at hR
  unfold refPtrBody at hR
  rw [iteF _ (show isCursorOption (.box (.vec (.int w s))) = false from rfl),
    iteF _ (show isKeyEnumReceiverV2 (.box (.vec (.int w s))) = false
      from rfl)] at hR
  let ⟨_, hR⟩ := of_err_ite hR
  rw [show layoutOfTyV2 (.box (.vec (.int w s))) = some ⟨8, 3⟩ from rfl] at hR
  dsimp only at hR
  unfold readOwnedRefV2
  rw [iteF (isUnsizedTy (.box (.vec (.int w s))) ||
    !isOwnedDataTyV2 (.box (.vec (.int w s)))) rfl, h]
  dsimp only
  cases hP : p.allocId with
  | none =>
    rw [hP] at hR
    dsimp only at hR
    rw [show Nat.blt 0 8 = true from rfl, Bool.or_true] at hR
    cases hR
  | some aid =>
    rw [hP] at hR
    dsimp only at hR
    cases hF : findAllocation aid m.allocations with
    | none => rw [hF] at hR; cases hR
    | some a =>
      rw [hF] at hR
      dsimp only at hR
      let ⟨hG, hR⟩ := of_err_ite hR
      let ⟨_, hR⟩ := of_err_ite hR
      rw [show tyContainsUnsafeCellOrAtomic (.box (.vec (.int w s))) = false
        from rfl, iteF false rfl] at hR
      let ⟨hG1, hAl⟩ := or_false_of hG
      let ⟨hLv, hBd⟩ := or_false_of hG1
      have hAcc : AccV2 m false aid p.offsetBytes.toNat 8 3 a :=
        ⟨hF, not_false_true hLv, fun hM => (by cases hM),
          Nat.le_of_ble_eq_true (not_false_true hBd), not_false_true hAl⟩
      dsimp only
      unfold loadIndirectV2
      rw [show layoutOfTyV2 (.box (.vec (.int w s))) = some ⟨8, 3⟩ from rfl]
      dsimp only
      rw [hAcc.read]
      dsimp only
      cases hD : decodeValV2 profileV2TargetEndian (.box (.vec (.int w s)))
          ((a.bytes.drop p.offsetBytes.toNat).take 8) with
      | error k => rw [hD] at hR; cases hR
      | ok o =>
        cases o with
        | none => rw [hD] at hR; cases hR
        | some x =>
          rw [hD] at hR
          dsimp only at hR
          let ⟨_, hW⟩ := walk_of_valid hR
          cases x with
          | boxPtr bp n =>
            cases n with
            | some n => cases hW
            | none =>
              let ⟨vm, bid, ba, hB⟩ := boxWalk_inv hW
              exact ⟨bp, vm, bid, ba, rfl, hB⟩
          | _ => cases hW

/-- `Box::clone` of a box that holds a `Vec` of integers. -/
theorem boxVecClone_int {m : MemoryState} {w : IntWidth} {s copies : Bool}
    {p : PtrVal} (hF : FreshV2 m)
    (h : refValidInMem m .shared (.box (.vec (.int w s))) (.ptr p) = .ok ()) :
    ∃ q vm' bid' ba' m', execCoreCallOpWithMemOutcome m
      (.structural (.clone (.box (.vec (.int w s))) copies))
      [(.ref .shared (.box (.vec (.int w s))), .ptr p)]
      (.box (.vec (.int w s))) = .ok (.boxPtr q none) m' ∧
      BoxVecV2 m' true w s q vm' bid' ba' ∧
      FramedV2 (fun _ => False) m m' ∧ FreshV2 m' := by
  let ⟨bp, vm, bid, ba, hRd, hB⟩ := boxVec_of_refValid h
  -- The new box, then the clone of the `Vec` in it.
  have hNo : FramedV2 (fun _ => False) m (allocMem m 24 3) := allocMem_framed
  have hB1 := hB.framed hNo (fun h => h) (fun _ _ h => h)
  have hF1 : FreshV2 (allocMem m 24 3) := allocMem_fresh hF
  have hSz : vm.len.toNat * w.byteSize < isizeMaxBytes :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hB1.buf.len_le)
      hB1.buf.size_lt
  let ⟨ip, m2, hC, hNew⟩ := cloneBuf_int s copies
    (f := fun m' v' => cloneValV2 copies m' (.int w s) v') hF1 hSz
    (fun m1 hFr => (hB1.buf.framed hFr (fun _ _ hN => hN)).readElems
      (Nat.le_of_eq (Nat.zero_add _)))
  let ⟨ip', ic, il, hV, hB2, _, hId⟩ := hNew.shape
  let ⟨E, hEnc⟩ : ∃ E, encodeValV2 profileV2TargetEndian (.vec (.int w s))
      (.vec ip' ic il) = .ok E := by
    refine ⟨encodeVecHandleV2 .little ip' ic il, ?_⟩
    rw [encodeValV2_vec, hB2.width]
    exact stepF rfl (stepF (not_true_false hB2.cap_lt) rfl)
  let ⟨hDec, hLen⟩ := decode_encode_vec hEnc
  -- Writing the handle to the new box.
  have hAcc := (allocMem_acc hF 24 3).frame
    (sameAt_of_framed hNew.framed (allocMem_acc hF 24 3).find (fun h => h))
  let ⟨m3, hW⟩ := hAcc.write hLen
  let ⟨_, hFr3, hFresh3, _, hFind⟩ := writeBytes_inv hW
  let ⟨a1, hA1, _, _, _, _, hA2⟩ := hFind (by rw [hLen]; rfl)
  have hEq := hA1.symm.trans hAcc.find
  injection hEq with hEq
  subst hEq
  have hBytes : ([] ++ E ++ (List.replicate 24 AllocByte.uninit).drop
      (0 + E.length)) = E := by
    rw [Nat.zero_add, List.nil_append, hLen,
      show (List.replicate 24 AllocByte.uninit).drop 24 = [] from rfl,
      List.append_nil]
  dsimp only at hA2
  rw [List.take_zero, hBytes] at hA2
  have hNe : ∀ b, ip'.allocId = some b → b ≠ m.nextAllocId := by
    intro b hb hE
    have hLe := hId b hb
    rw [hE] at hLe
    exact Nat.lt_irrefl _ hLe
  refine ⟨⟨some m.nextAllocId, 0, .isize⟩, ⟨.int w s, ip', ic, il⟩,
    m.nextAllocId, _, m3, ?_, ⟨rfl, rfl, rfl, ⟨hA2, rfl, fun _ => rfl, ?_,
      hAcc.aligned⟩, hLen, rfl, hDec, hB2.framed hFr3 (fun b hb => hNe b hb),
      fun hE => hNe _ hE rfl⟩, ?_, hFresh3 (hNew.fresh hF1)⟩
  · change (if (!MirTy.beq (.box (.vec (.int w s))) (.box (.vec (.int w s))) ||
        !MirTy.beq (.box (.vec (.int w s))) (.box (.vec (.int w s)))) = true
      then CoreCallOutcome.fault .unsupported
      else CoreCallOutcome.ofExcept
        (evalStructuralClone m (.box (.vec (.int w s))) copies p)) = _
    rw [tyBeq, iteF (!true || !true) rfl]
    have hBuf : cloneBufV2 copies
        (fun m' v' => cloneValV2 copies m' (.vec (.int w s)) v') m
        (.vec (.int w s)) ⟨24, 3⟩ bp 1 =
        .ok (⟨some m.nextAllocId, 0, .isize⟩, m3) := by
      unfold cloneBufV2
      rw [iteF (Nat.beq (1 * 24) 0) rfl, allocHeapBuffer_eq]
      dsimp only
      rw [iteF (clonesBytesV2 copies (.vec (.int w s))) rfl, hB1.elems]
      dsimp only
      have hVal : cloneValV2 copies (allocMem m 24 3) (.vec (.int w s))
          (.vec vm.ptr vm.cap vm.len) = .ok (.vec ip' ic il, m2) := by
        rw [cloneVal_vec, layout_int]
        dsimp only
        rw [hC]
        dsimp only
        rw [hV]
      have hVals : cloneValsV2
          (fun m' v' => cloneValV2 copies m' (.vec (.int w s)) v')
          (allocMem m 24 3) [.vec vm.ptr vm.cap vm.len] =
            .ok ([.vec ip' ic il], m2) := by
        unfold cloneValsV2
        rw [hVal]
        rfl
      rw [hVals]
      dsimp only
      unfold encodeValListWith
      rw [hEnc]
      unfold encodeValListWith
      dsimp only
      rw [List.append_nil]
      cases E with
      | nil => cases hLen
      | cons e0 es =>
        unfold writeBufBytesV2
        dsimp only
        rw [show UInt64.toNat 0 + 0 * 24 = 0 from rfl, hW]
    unfold evalStructuralClone
    rw [hRd]
    change CoreCallOutcome.ofExcept (match layoutOfTyV2 (.vec (.int w s)) with
      | none => .error .unsupported
      | some lay =>
        match cloneBufV2 copies
            (fun m' v' => cloneValV2 copies m' (.vec (.int w s)) v') m
            (.vec (.int w s)) lay bp 1 with
        | .error k => .error k
        | .ok (p, m1) => .ok (.boxPtr p none, m1)) = _
    rw [layout_vec]
    dsimp only
    rw [hBuf]
    rfl
  · rw [hLen]
    exact Nat.le_refl 24
  · intro id b hb hNot
    refine hFr3 id b (hNew.framed id b (hNo id b hb hNot) hNot)
      (fun hE => ?_)
    rw [hE] at hb
    exact Nat.lt_irrefl _ (hF _ b hb)

/-- The span of a `Box` of a `Vec` handle. -/
theorem boxSpan_vec {w : IntWidth} {s : Bool} {bp : PtrVal} {bid : AllocId}
    (hId : bp.allocId = some bid) (hOff : bp.offsetBytes.toNat = 0) :
    ownedBufAccessSpansWithMut true (.vec (.int w s)) bp 1 =
      [(true, bid, 0, 24)] := by
  cases bp
  cases hId
  change [(true, bid, UInt64.toNat _, 24)] = _
  rw [hOff]

/-- A box that holds a `Vec` of integers can be returned. -/
theorem return_boxVec {m : MemoryState} {w : IntWidth} {s : Bool}
    {bp : PtrVal} {vm : VecModel} {bid : AllocId} {ba : Allocation}
    (h : BoxVecV2 m true w s bp vm bid ba) :
    checkValV2 (.boxPtr bp none) (.box (.vec (.int w s))) = true ∧
      refsValidInMem m (.box (.vec (.int w s))) (.boxPtr bp none) = true ∧
      spansPairwiseDisjoint (valueAccessSpans m (.box (.vec (.int w s)))
        (.boxPtr bp none)) = true := by
  let ⟨vis', hW⟩ := boxWalk_ok (k := m.allocations.length) h
  refine ⟨(checkValV2_boxPtr_iff rfl).mpr ⟨bp, rfl, h.width⟩, ?_, ?_⟩
  · have hV := valid_of_walk hW
    change (match recOwnedValidFromV2 m true [] (.box (.vec (.int w s)))
        (.boxPtr bp none) with
      | .ok () => true
      | .error _ => false) = true
    rw [hV]
  · have hE : valueAccessSpans m (.box (.vec (.int w s))) (.boxPtr bp none) =
        ownedBufAccessSpansWithMut true (.int w s) vm.ptr vm.cap ++
          [(true, bid, 0, 24)] := by
      change ([] ++ (match heapElemsOfV2 m (.vec (.int w s)) bp
          (UInt64.toNat 1) with
        | .error _ => []
        | .ok vs => [] ++ collectValSpansV2
            (nestedOwnedSpansAtV2 m (m.allocations.length + 1) true true
              (.vec (.int w s))) vs)) ++
        ownedBufAccessSpansWithMut true (.vec (.int w s)) bp 1 = _
      rw [show heapElemsOfV2 m (.vec (.int w s)) bp (UInt64.toNat 1) =
        .ok [.vec vm.ptr vm.cap vm.len] from h.elems, boxSpan_vec h.id h.off]
      change (ownedBufAccessSpansWithMut true (.int w s) vm.ptr vm.cap ++ []) ++
        [(true, bid, 0, 24)] = _
      rw [List.append_nil]
    rw [hE]
    exact spanBuf_disjoint h.ne

/-! ## Function bodies that call one operation -/

/-- A reference argument of a function is valid at entry. -/
theorem refValid_of_refsValid {m : MemoryState} {r : Mutability} {pt : MirTy}
    {v : Val} (h : refsValidInMem m (.ref r pt) v = true) :
    refValidInMem m r pt v = .ok () := by
  unfold refsValidInMem at h
  cases hR : refValidInMem m r pt v with
  | ok u => rfl
  | error k => rw [hR] at h; cases h

/-- Whether the slot of a local is live. -/
@[expose] def slotLive : LocalSlot → Bool
  | .dead => false
  | .immediate _ | .indirect _ | .partialTuple _ | .movedEnumDiscr _ => true

/-- A core call that panics or returns, in a program that aborts on a panic:
the caller only has to run on from the returned value. -/
theorem runsV2_coreCall {p : Program} {body : Body} {bb : BasicBlock}
    {defId : DefId} {b i : Nat} {l locals1 : List LocalSlot}
    {cm : CallerMemory} {m m1 : MemoryState} {op : CoreCallOp}
    {args : List Operand} {dst : Place} {target : BasicBlockId}
    {uw : UnwindAction} {dstTy : MirTy} {typedArgs : List (MirTy × Val)}
    {slot : LocalSlot} {post : TerminalOut → Prop}
    {Q : Val → MemoryState → Prop}
    (hCall : execCoreCallOpWithMemOutcome m1 op typedArgs dstTy = .panicked ∨
      ∃ v m2, execCoreCallOpWithMemOutcome m1 op typedArgs dstTy = .ok v m2 ∧
        Q v m2)
    (hAbort : post (.aborted (extractCallerMemory cm m1)))
    (hNext : ∀ v m2, Q v m2 → ∃ l2,
      writePlaceV2 body.locals locals1 m2 dst dstTy v = .ok (l2, m2) ∧
      RunsV2 p post (stateV2 (frameV2 defId target 0 l2) cm m2))
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hEnd : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .coreCall op args dst (some target) uw)
    (hEmp : dst.projection.isEmpty = true)
    (hDstTy : Trusted.MirSemantics.getElem? body.locals dst.localId =
      some dstTy)
    (hArgs : evalArgOperandsV2 body.locals l m args =
      .ok (typedArgs, locals1, m1))
    (hLive : Trusted.MirSemantics.getElem? locals1 dst.localId = some slot)
    (hNeDead : slotLive slot = true)
    (hLocal : p.hasLocalPanicHandler = false)
    (hPs : p.panicStrategy = .abort)
    (hUw : (fun
      | .cleanup _ => false
      | .continue_ | .unreachable | .terminate => true) uw = true)
    (hAdm : coreCallOperandsAdmittedV2 l op args dst = true)
    (hDispatch : execCoreCallOpInBodyOutcome body m1 op typedArgs dstTy =
      execCoreCallOpWithMemOutcome m1 op typedArgs dstTy) :
    RunsV2 p post (stateV2 (frameV2 defId b i l) cm m) := by
  cases hCall with
  | inl hPan =>
    exact runsV2_done (evalStepV2_coreCall_panicked (callers := [])
      (f := frameV2 defId b i l) hBody hBB hStmt hEnd hTerm hEmp hDstTy hArgs
      hLive (fun hE => by rw [hE] at hNeDead; cases hNeDead) hPan hLocal hPs
      hUw hAdm hDispatch) hAbort
  | inr hOk =>
    let ⟨v, m2, hEx, hQ⟩ := hOk
    let ⟨l2, hWr, hRest⟩ := hNext v m2 hQ
    exact runsV2_step (evalStepV2_coreCall_ok (callers := [])
      (f := frameV2 defId b i l) hBody hBB hStmt hEnd hTerm hEmp hDstTy hArgs
      hEx hWr hAdm hDispatch) hRest

/-- The arguments of a function whose first parameter is a reference to a sized
type, and the state in which it starts. -/
theorem entry_ref {prog : Program} {id : DefId} {body : Body} {q : Query}
    {r : Mutability} {pt : MirTy} {tys : List MirTy}
    (hV : ValidEntryArgsV2 body q)
    (hAdm : BodyStaticAdmittedV2 prog body = true)
    (hBody : Trusted.MirSemantics.getElem? prog.bodies id = some body)
    (hTys : (body.locals.drop 1).take body.argumentCount = .ref r pt :: tys)
    (hNoRaw : tyListHasRawPtrV2 (.ref r pt :: tys) = false)
    (hSized : isUnsizedTy pt = false)
    (hNotFmt : (MirTy.beq pt .fmtFormatter && Mutability.beq r .shared) =
      false) :
    ∃ p rest, q.args = .ptr p :: rest ∧
      checkValV2 (.ptr p) (.ref r pt) = true ∧
      refValidInMem (entryMemoryWithCaller q.callerMem) r pt (.ptr p) =
        .ok () ∧
      checkArgsMatchV2 rest tys = true ∧
      refsValidInMemList (entryMemoryWithCaller q.callerMem) tys rest = true ∧
      spansPairwiseDisjoint (valueAccessSpansList
        (entryMemoryWithCaller q.callerMem) (.ref r pt :: tys)
        (.ptr p :: rest)) = true ∧
      initStateV2 (entryProgForBody prog id) q = .ok (stateV2
        (frameV2 id 0 0 (initLocalsLoop body (.ptr p :: rest) 0 body.locals))
        q.callerMem (entryMemoryWithCaller q.callerMem)) := by
  have hInit := BodyCtx.initStateV2_ok_frameV2 ⟨prog, id, body⟩ hBody hAdm hV
    (by dsimp only; rw [hTys]; exact hNoRaw)
  let ⟨_, hChk, hRefs, hD, _⟩ := hV
  rw [hTys] at hChk hRefs hD
  let ⟨v, rest, hQ, hC, hRest⟩ := checkArgsMatchV2_cons_iff.mp hChk
  rw [hQ] at hRefs hD
  dsimp only at hInit
  rw [hQ] at hInit
  have hR := refValid_of_refsValid (Anneal.InitLemmas.bool_and_left hRefs)
  let ⟨p, hP, _⟩ := (checkValV2_ref_sized_iff hSized hNotFmt).mp hC
  subst hP
  exact ⟨p, rest, hQ, hC, hR, hRest, Anneal.InitLemmas.bool_and_right hRefs,
    hD, hInit⟩

/-- `entry_ref` for a reference to a `Vec` of integers. -/
theorem entry_vec {prog : Program} {id : DefId} {body : Body} {q : Query}
    {r : Mutability} {w : IntWidth} {s : Bool} {tys : List MirTy}
    (hV : ValidEntryArgsV2 body q)
    (hAdm : BodyStaticAdmittedV2 prog body = true)
    (hBody : Trusted.MirSemantics.getElem? prog.bodies id = some body)
    (hTys : (body.locals.drop 1).take body.argumentCount =
      .ref r (.vec (.int w s)) :: tys)
    (hNoRaw : tyListHasRawPtrV2 tys = false) :
    ∃ p rest vm aid a, q.args = .ptr p :: rest ∧
      checkValV2 (.ptr p) (.ref r (.vec (.int w s))) = true ∧
      refValidInMem (entryMemoryWithCaller q.callerMem) r (.vec (.int w s))
        (.ptr p) = .ok () ∧
      VecAtV2 (entryMemoryWithCaller q.callerMem) (Mutability.beq r .mut) w s
        p vm aid a ∧
      checkArgsMatchV2 rest tys = true ∧
      refsValidInMemList (entryMemoryWithCaller q.callerMem) tys rest = true ∧
      spansPairwiseDisjoint (valueAccessSpansList
        (entryMemoryWithCaller q.callerMem) (.ref r (.vec (.int w s)) :: tys)
        (.ptr p :: rest)) = true ∧
      initStateV2 (entryProgForBody prog id) q = .ok (stateV2
        (frameV2 id 0 0 (initLocalsLoop body (.ptr p :: rest) 0 body.locals))
        q.callerMem (entryMemoryWithCaller q.callerMem)) := by
  let ⟨p, rest, hQ, hC, hR, hRest, hRefs, hD, hInit⟩ :=
    entry_ref hV hAdm hBody hTys hNoRaw rfl rfl
  let ⟨vm, aid, a, hAt⟩ := vecAt_of_refValid hR
  exact ⟨p, rest, vm, aid, a, hQ, hC, hR, hAt, hRest, hRefs, hD, hInit⟩

end Anneal.VecOpsV2

end
