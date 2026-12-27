-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SharedFrame
import SharedOption
import ReadMir
import PageInputSpec
import Anneal.MirWp.V2Memory.Refs
import Init.Data.List.Lemmas

namespace SharedTry
open SharedHeap Trusted.MirAst Trusted.MirSemantics TbTrace Anneal.MirWp

abbrev refBytes := MirTy.ref .shared (.slice (.int .i8 false))
abbrev pagePtr (off : Nat) : PtrVal := ⟨some 1, UInt64.ofNat off, .isize⟩
abbrev subslice (off len : Nat) := Val.slicePtr (pagePtr off) (UInt64.ofNat len)
abbrev wrapped (t : Nat) := TbTagVal.some (.seq [tag t])

variable {s : StateTb} {x : Loans} {t off len : Nat} {xs : Spec.Bytes}

-- The loan tracks live bytes and their permissions. The payload check also
-- needs initialized bytes, which follow from the page's storage format.
theorem pageSlice {m : MemoryState}
    (page : findAllocation 1 m.allocations =
      some ⟨1, 0, .shared, PageInput.storage xs, true⟩)
    (small : xs.length < isizeMaxBytes) (room : off + len ≤ xs.length) :
    Found m 1 xs.length ∧
    (pagePtr off).offsetBytes.toNat + (UInt64.ofNat len).toNat * 1 ≤ xs.length ∧
    refValidInMem m .shared (.slice (.int .i8 false)) (subslice off len) =
      .ok () := by
  let a : Allocation := ⟨1, 0, .shared, PageInput.storage xs, true⟩
  have size : a.bytes.length = xs.length := List.length_map _
  have found : Found m 1 xs.length :=
    ⟨a, (CountRoots.miriFindAllocation_eq 1 _).trans page, rfl, size⟩
  have init (bs : Spec.Bytes) :
      isSliceAllInit (PageInput.storage bs) = true := by
    induction bs with
    | nil => rfl
    | cons _ _ ih => exact ih
  have fits : off + len < Nat.pow 2 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt room small) (by decide)
  have pos := toNat_uint64_ofNat_lt
    (Nat.lt_of_le_of_lt (Nat.le_add_right off len) fits)
  have count := toNat_uint64_ofNat_lt
    (Nat.lt_of_le_of_lt (Nat.le_add_left len off) fits)
  have limit : len < isizeMaxBytes :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left len off) room) small
  have bound : isInBounds a off len = true := by
    unfold isInBounds
    rw [size]
    exact Nat.ble_eq_true_of_le room
  refine ⟨found, ?_, ?_⟩
  · dsimp only [pagePtr]
    rw [pos, count, Nat.mul_one]
    exact room
  · apply refValidInMem_of_sliceCheck (v := subslice off len)
    unfold sliceFromRawPartsCheck sliceRefRawCheck
    dsimp only [pagePtr]
    rw [pos, count, Nat.mul_one, blt_true_of_lt limit, page]
    dsimp only
    rw [bound, isAligned_zero]
    change (if !isSliceAllInit (((PageInput.storage xs).drop off).take len)
      then Except.error FaultKind.undefined else .ok (subslice off len)) = _
    rw [isSliceAllInit_take len _ (isSliceAllInit_drop off _ (init xs))]
    rfl

private theorem branchValue {m : MemoryState}
    (good : refValidInMem m .shared (.slice (.int .i8 false))
      (subslice off len) = .ok ()) :
    execCoreCallOpWithMemOutcome m (.tryBranchOption refBytes)
      [(ReadMir.ty_17, .adtVal 1 (.tuple [subslice off len]))] ReadMir.ty_14 =
    .ok (.adtVal 0 (.tuple [subslice off len])) m := by
  have payload : tryPayloadValidV2 m refBytes (subslice off len) = true := by
    unfold tryPayloadValidV2
    rw [refsValidInMem, good]
    rfl
  change CoreCallOutcome.ofExcept
    (if !tryPayloadValidV2 m refBytes (subslice off len) then
      .error .undefined else .ok (.adtVal 0 (.tuple [subslice off len]), m)) = _
  rw [payload]
  rfl

-- Both the Some argument and the Continue result put the slice in the
-- only field of their active variant. Each retag wraps the new pointer tag.
private theorem wrapBorrow {before after : StateTb} {frame : Option Nat}
    {mode : MiriRetagMode} {writes : Bool} {p : PtrVal} {n : UInt64} {u : Nat}
    (step : tbReborrowOnePtr before frame mode writes .shared false p (tag t)
      {} (n.toNat * 1) = .ok (after, tag u)) :
    tbReborrowVal before frame mode writes ReadMir.ty_17
        (.adtVal 1 (.tuple [.slicePtr p n])) (wrapped t) {} none [] =
      .ok (after, wrapped u) ∧
    tbReborrowVal before frame mode writes ReadMir.ty_14
        (.adtVal 0 (.tuple [.slicePtr p n])) (wrapped t) {} none [] =
      .ok (after, wrapped u) := by
  have fields (id : Nat) :
      tbReborrowStructFields [] [] frame mode writes id 0 [.slicePtr p n]
        before [refBytes] [tag t] = .ok (after, [tag u]) := by
    change (match tbReborrowOnePtr before frame mode writes .shared false p
        (tag t) {} (n.toNat * 1) with
      | .error k => Except.error k
      | .ok (st, tv) => .ok (st, [tv])) = _
    rw [step]
  have variant (lay : StructLayout) :
      tbReborrowValCore [] [] frame mode writes (.tuple [.slicePtr p n])
        before (.struct_ lay [refBytes]) (.seq [tag t]) {} none =
      .ok (after, .seq [tag u]) := by
    change (match tbReborrowStructFields [] [] frame mode writes lay.id 0
        [.slicePtr p n] before [refBytes] [tag t] with
      | .error k => Except.error k
      | .ok (st, ts) => .ok (st, TbTagVal.seq ts)) = _
    rw [fields]
  constructor <;>
    change (match tbReborrowValCore [] [] frame mode writes
        (.tuple [.slicePtr p n]) before (.struct_ _ [refBytes])
        (.seq [tag t]) {} none with
      | .error k => Except.error k
      | .ok (st, tv) => .ok (st, TbTagVal.some tv)) = _ <;>
    rw [variant]

private theorem beginCall {size : Nat}
    (rules : Rules) (valid : Valid s.mem x) (found : Found s.mem 1 size)
    (known : x.known 1 t)
    (room : (pagePtr off).offsetBytes.toNat + (UInt64.ofNat len).toNat * 1 ≤
      size) :
    ∃ y, tbBeginTransientSliceCall {} {} (x.apply s) ReadMir.ty_17
        (.adtVal 1 (.tuple [subslice off len])) (wrapped t) [] =
        .ok (x.frame, y.apply s, wrapped x.next) ∧
      Valid s.mem y ∧ Active x y 1 := by
  let ⟨tree, y, start, borrow, frame, next, validY, active⟩ :=
    rules.beginCall s.mem x valid 1 size found t _ _ true known room
  let st := { x.apply s with tbState := tree, nextFrameId := x.frame + 1 }
  have step : tbReborrowOnePtr st (some x.frame) .fnEntry true .shared false
      (pagePtr off) (tag t) {} ((UInt64.ofNat len).toNat * 1) =
      .ok (y.apply s, tag x.next) := by
    simp only [tbReborrowOnePtr, st, Loans.apply, tbExtractPtrTag?,
      tag, borrow, Nat.beq_refl, ite_true, frame, next]
  refine ⟨y, ?_, validY, active⟩
  dsimp only [tbBeginTransientSliceCall, Loans.apply]
  rw [start]
  dsimp only
  have input := (wrapBorrow step).1
  dsimp only [st, Loans.apply] at input
  rw [input]

-- The result uses a fresh loan derived from the protected input. Releasing
-- the protector must keep that result tag and every earlier loan usable.
theorem tryBranchOption (rules : Rules) (valid : Valid s.mem x)
    (page : findAllocation 1 s.mem.allocations =
      some ⟨1, 0, .shared, PageInput.storage xs, true⟩)
    (known : x.known 1 t) (small : xs.length < isizeMaxBytes)
    (room : off + len ≤ xs.length) (i : Nat) :
    ∃ y u, execCoreCallTb {} i {} (x.apply s) (.tryBranchOption refBytes)
        [(ReadMir.ty_17, .adtVal 1 (.tuple [subslice off len]))]
        [wrapped t] ReadMir.ty_14 [] =
        (.ok (.adtVal 0 (.tuple [subslice off len])) s.mem, wrapped u,
          y.apply s) ∧
      Valid s.mem y ∧ Extends x y ∧ y.known 1 u := by
  let ⟨found, bound, good⟩ := pageSlice page small room
  let ⟨y, start, validY, active⟩ := beginCall rules valid found known bound
  let ⟨z, step, validZ, more, fresh⟩ :=
    SharedUse.borrow (p := pagePtr off) rules validY found active.tagged
      rfl bound
  let ⟨w, finish, validW, kept, keep⟩ :=
    SharedOption.endCall rules valid validZ found (active.extend more)
      (.adtVal 0 (.tuple [subslice off len])) (wrapped y.next)
  refine ⟨w, y.next, ?_, validW, kept, keep 1 _ fresh⟩
  dsimp only [execCoreCallTb]
  rw [start]
  dsimp only
  rw [show (y.apply s).mem = s.mem from rfl, branchValue good]
  change tbEndTransientSliceCall x.frame
    (match tbReborrowVal (y.apply s) none .default_ false ReadMir.ty_14
        (.adtVal 0 (.tuple [subslice off len])) (wrapped x.next) {} none [] with
      | .error k => (.fault k, .none, y.apply s)
      | .ok (st, tv) =>
        (.ok (.adtVal 0 (.tuple [subslice off len])) st.mem, tv, st)) = _
  rw [(wrapBorrow step).2]
  exact finish

variable {tys : List MirTy} {ls : Slots} {ts : TbTrace.Tags} {i k : Nat}
  {m : MemoryState}

private theorem reborrow (rules : Rules) (valid : Valid s.mem x)
    (page : findAllocation 1 s.mem.allocations =
      some ⟨1, 0, .shared, PageInput.storage xs, true⟩)
    (known : x.known 1 t) (small : xs.length < isizeMaxBytes)
    (room : off + len ≤ xs.length) :
    ∃ y, refValidInMemTb (x.apply s).mem .shared (.slice (.int .i8 false))
        (subslice off len) {} none [] = .ok () ∧
      tbReborrowVal (x.apply s) none .default_ false refBytes
        (subslice off len) (tag t) {} none [] = .ok (y.apply s, tag x.next) ∧
      Valid s.mem y ∧ Extends x y ∧ y.known 1 x.next := by
  let ⟨found, bound, good⟩ := pageSlice page small room
  let ⟨y, step, validY, more, fresh⟩ :=
    SharedUse.borrow (p := pagePtr off) rules valid found known rfl bound
  exact ⟨y, good, step, validY, more, fresh⟩

theorem useRetag {place : Place} (rules : Rules) (valid : Valid s.mem x)
    (page : findAllocation 1 s.mem.allocations =
      some ⟨1, 0, .shared, PageInput.storage xs, true⟩)
    (known : x.known 1 t) (small : xs.length < isizeMaxBytes)
    (room : off + len ≤ xs.length)
    (copy : evalOperandToSlotTb tys ls ts (x.apply s) (.copy place) =
      .ok (refBytes, some (subslice off len), tag t, ls, ts, x.apply s)) :
    ∃ y, evalRvalueTb {} (some k) tys ls ts (x.apply s) refBytes
        (.useRetag (.copy place)) [] =
        .ok (subslice off len, tag x.next, ls, ts, y.apply s) ∧
      Valid s.mem y ∧ Extends x y ∧ y.known 1 x.next := by
  let ⟨y, good, step, validY, more, fresh⟩ :=
    reborrow rules valid page known small room
  refine ⟨y, ?_, validY, more, fresh⟩
  have checked : refsValidInMemTb (x.apply s).mem refBytes (subslice off len)
      {} none [] [] = .ok () := good
  dsimp only [evalRvalueTb]
  rw [copy]
  dsimp only [lookupLocalFacts, lookupPointeeSize]
  rw [checked, step]
  rfl

-- A copy from the active Continue field projects the corresponding tag
-- out of the variant and its one-field tuple. The source stays live.
theorem useField (rules : Rules) (valid : Valid m x)
    (page : findAllocation 1 m.allocations =
      some ⟨1, 0, .shared, PageInput.storage xs, true⟩)
    (known : x.known 1 t) (small : xs.length < isizeMaxBytes)
    (room : off + len ≤ xs.length)
    (ty : Trusted.MirSemantics.getElem? tys i = some ReadMir.ty_14)
    (val : Trusted.MirSemantics.getElem? ls i =
      some (slot (.adtVal 0 (.tuple [subslice off len]))))
    (tv : Trusted.MirSemantics.getElem? ts i = some (wrapped t)) :
    SharedSteps.Reads x m {} k tys ls ts refBytes
      (.useRetag (.copy ⟨i, [.downcast 0, .field 0 refBytes]⟩))
      (subslice off len) (tag x.next) (fun y => y.known 1 x.next) := by
  intro st eq
  subst m
  apply useRetag rules valid page known small room
  have field : readPlaceV2 tys ls (x.apply st).mem false
      ⟨i, [.downcast 0, .field 0 refBytes]⟩ =
      .ok (refBytes, some (subslice off len), ls, (x.apply st).mem) := by
    dsimp only [readPlaceV2]
    rw [ty, val]
    rfl
  dsimp only [evalOperandToSlotTb, readPlaceTb]
  rw [ty, val]
  dsimp only [slot, tbTouchIndexProjs, resolveIndexProjsV2, consResolvedProjV2]
  rw [Bool.false_and, ite_bool_false (b := false) rfl]
  dsimp only
  rw [field]
  dsimp only
  rw [val, tv]
  rfl

theorem useLocal (rules : Rules) (valid : Valid m x)
    (page : findAllocation 1 m.allocations =
      some ⟨1, 0, .shared, PageInput.storage xs, true⟩)
    (known : x.known 1 t) (small : xs.length < isizeMaxBytes)
    (room : off + len ≤ xs.length)
    (ty : Trusted.MirSemantics.getElem? tys i = some refBytes)
    (val : Trusted.MirSemantics.getElem? ls i = some (slot (subslice off len)))
    (tv : Trusted.MirSemantics.getElem? ts i = some (tag t)) :
    SharedSteps.Reads x m {} k tys ls ts refBytes (.useRetag (.copy ⟨i, []⟩))
      (subslice off len) (tag x.next) (fun y => y.known 1 x.next) := by
  intro st eq
  subst m
  apply useRetag rules valid page known small room
  dsimp only [evalOperandToSlotTb, readPlaceTb]
  rw [ty, val, tv]
  rfl

-- For an immediate shared slice, &*p and a retagged copy of p perform
-- the same validity check and create the same fresh loan.
theorem refDeref (rules : Rules) (valid : Valid m x)
    (page : findAllocation 1 m.allocations =
      some ⟨1, 0, .shared, PageInput.storage xs, true⟩)
    (known : x.known 1 t) (small : xs.length < isizeMaxBytes)
    (room : off + len ≤ xs.length)
    (ty : Trusted.MirSemantics.getElem? tys i = some refBytes)
    (val : Trusted.MirSemantics.getElem? ls i = some (slot (subslice off len)))
    (tv : Trusted.MirSemantics.getElem? ts i = some (tag t)) :
    SharedSteps.Reads x m {} k tys ls ts refBytes (.ref .shared ⟨i, [.deref]⟩)
      (subslice off len) (tag x.next) (fun y => y.known 1 x.next) := by
  intro st eq
  subst m
  let ⟨y, good, step, validY, more, fresh⟩ :=
    reborrow rules valid page known small room
  refine ⟨y, ?_, validY, more, fresh⟩
  change evalRefRvalueTb {} k tys ls ts (x.apply st) refBytes
    .shared ⟨i, [.deref]⟩ [] = _
  dsimp only [evalRefRvalueTb, lookupLocalFacts, lookupPointeeSize]
  rw [ty, val, tv]
  dsimp only [refBytes, slot, readSlotValTb, Option.getD]
  rw [good, step]
  rfl

end SharedTry
