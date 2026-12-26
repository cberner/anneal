-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriteCount

namespace Write
open Trusted.MirAst Trusted.MirSemantics Spec PageInput
open Anneal.MirWp Anneal.InitLemmas Anneal.MirSymExec.V2.ProgramExec

-- Taking &[u8; 2] materializes the array in a fresh stack allocation.
abbrev temp (m : MemoryState) (x y : BitVec 8) :=
  extend m pairLayout (storage [x, y]) true

private theorem saved (x y : BitVec 8) :
    stored pairTy (arrayVal [x, y]) = storage [x, y] := by
  unfold stored
  rw [store_pair]

theorem temp_ref {m : MemoryState} (fresh : Fresh m) (x y : BitVec 8) :
    refValidInMem (temp m x y) .shared pairTy (.ptr (pointer m)) = .ok () := by
  have find := find_extend fresh pairLayout (storage [x, y]) true
  have decode := (pair_round x y).bytes.2.2
  rw [saved] at decode
  dsimp only [refValidInMem, pointer, temp, pairTy]
  rw [find]
  change (match decodeValV2 profileV2TargetEndian pairTy (storage [x, y]) with
    | .ok (some v) =>
      recOwnedValidFromV2 (temp m x y) false [m.nextAllocId] pairTy v
    | .ok none => .error .undefined
    | .error k => .error k) = _
  rw [decode]
  rfl

theorem temp_slice {m : MemoryState} (fresh : Fresh m) (x y : BitVec 8) :
    refValidInMem (temp m x y) .shared (.slice byteTy)
      (.slicePtr (pointer m) 2) = .ok () := by
  apply refValidInMem_of_sliceCheck (v := .slicePtr (pointer m) 2)
  change sliceFromRawPartsCheck (temp m x y) false 1 0 (pointer m) 2 = _
  unfold sliceFromRawPartsCheck
  have raw : sliceRefRawCheck (temp m x y) false 1 0 (pointer m) 2 =
      .ok (some (stackAlloc m pairLayout (storage [x, y]) true)) := by
    dsimp only [sliceRefRawCheck, pointer, temp]
    rw [find_extend fresh]
    rfl
  rw [raw]
  rfl

theorem borrow_pair {ts : List MirTy} {ls ls' : List LocalSlot}
    {m : MemoryState} {id : LocalId} {vt : List VTableDesc}
    {x y : BitVec 8} (fresh : Fresh m)
    (ty : Trusted.MirSemantics.getElem? ts id = some pairTy)
    (get : Trusted.MirSemantics.getElem? ls id =
      some (.immediate (some (arrayVal [x, y]))))
    (set : Trusted.MirSemantics.setElem? ls id (.indirect (address m)) =
      some ls') :
    evalRvalueV2 ts ls m (.ref .shared pairTy) (.ref .shared ⟨id, []⟩) vt =
      .ok (.ptr (pointer m), ls', temp m x y) := by
  have store := store_fresh fresh (pair_round x y)
  unfold spill at store
  rw [saved] at store
  have promote : promoteLocalToMemory ts ls m id =
      .ok (pairTy, address m, ls', temp m x y) := by
    unfold promoteLocalToMemory
    rw [ty, get]
    change (match storeIndirectV2 (allocateStack m pairLayout).1 pairTy
        (address m) (arrayVal [x, y]) with
      | .error k => Except.error k
      | .ok m' =>
        match Trusted.MirSemantics.setElem? ls id (.indirect (address m)) with
        | some l => Except.ok (pairTy, address m, l, m')
        | none => Except.error FaultKind.unsupported) = _
    rw [store, set]
  dsimp only [evalRvalueV2, evalRefRvalueV2]
  rw [promote]
  change (match refValidInMem (temp m x y) .shared pairTy (.ptr (pointer m)) with
    | .error k => Except.error k
    | .ok () => .ok (Val.ptr (pointer m), ls', temp m x y)) = _
  rw [temp_ref fresh]

theorem unsize {ts : List MirTy} {ls ls' : List LocalSlot}
    {m : MemoryState} {op : Operand} {vt : List VTableDesc}
    {x y : BitVec 8} (fresh : Fresh m)
    (get : evalOperandToSlotV2 ts ls (temp m x y) op =
      .ok (.ref .shared pairTy, some (.ptr (pointer m)), ls', temp m x y)) :
    evalRvalueV2 ts ls (temp m x y) sharedTy (.cast .unsize op sharedTy) vt =
      .ok (.slicePtr (pointer m) 2, ls', temp m x y) := by
  dsimp only [evalRvalueV2]
  rw [mirTy_beq_refl, get]
  dsimp only [sharedTy, pairTy]
  have array := temp_ref fresh x y
  unfold pairTy at array
  rw [array]
  change (match refValidInMem (temp m x y) .shared (.slice byteTy)
      (.slicePtr (pointer m) 2) with
    | .error k => Except.error k
    | .ok () => .ok (Val.slicePtr (pointer m) 2, ls', temp m x y)) = _
  rw [temp_slice fresh]

-- The scratch allocation is disjoint from the destination even if the
-- latter shares an allocation with other, unrelated caller data.
theorem stays {m : MemoryState} {p : PtrVal} {n : UInt64}
    (h : valid m p n) (pos : 0 < n.toNat) (extra : Allocation) :
    valid ⟨m.nextAllocId + 1, m.allocations ++ [extra], m.exposedAllocs⟩ p n := by
  let ⟨_, small, empty, full⟩ :=
    sliceFromRawPartsCheck_u8_inv (sliceCheck_of_refValidInMem h)
  cases aid : p.allocId with
  | none => exact False.elim (Nat.ne_of_gt pos (empty aid).2)
  | some id =>
    let ⟨a, get, live, bound, mutable, init⟩ := full id aid
    exact valid_of_find aid (findAllocation_append_left get) live
      (mutable rfl pos) small bound init

theorem copy_count {cm before after : CallerMemory} {p dst : PtrVal} {n : UInt64}
    {id : AllocId} {x y : BitVec 8} (hc : Same cm before)
    (hv : valid (heap cm before) dst 2)
    (hd : dst.allocId = some id) (hw : dst.width = .isize)
    (ho : dst.offsetBytes.toNat = p.offsetBytes.toNat + 2)
    (write : Written cm before after p n id 2 [x, y]) :
    let m := heap cm before
    execCoreCallOpWithMemOutcome (temp m x y) (.sliceCopyFromSlice byteTy)
      [(mutTy, .slicePtr dst 2), (sharedTy, .slicePtr (pointer m) 2)] .unit =
      .ok .unit (temp (heap cm after) x y) := by
  intro m
  let tmp := stackAlloc m pairLayout (storage [x, y]) true
  have fresh : Fresh m := hc.fresh
  have good : valid (temp m x y) dst 2 := stays hv (by decide) tmp
  have find : findAllocation m.nextAllocId (temp m x y).allocations =
      some tmp := find_extend fresh _ _ _
  have read : readBytes (temp m x y) (address m) 2 0 =
      .ok (storage [x, y]) :=
    readBytes_ok_of_alloc (m := temp m x y) (place := address m) find rfl rfl rfl
  have neq : Nat.beq m.nextAllocId id = false := by
    let ⟨_, _, _, full⟩ :=
      sliceFromRawPartsCheck_u8_inv (sliceCheck_of_refValidInMem hv)
    let ⟨a, h, _⟩ := full id hd
    have lt := fresh a (findAllocation_mem h)
    rw [findAllocation_allocId_eq h] at lt
    cases eq : Nat.beq m.nextAllocId id with
    | false => rfl
    | true => exact False.elim (Nat.ne_of_gt lt (Nat.eq_of_beq_eq_true eq))
  have wrote : writeBytes (temp m x y) ⟨id, dst.offsetBytes.toNat⟩ 0
      (storage [x, y]) = .ok (temp (heap cm after) x y) := by
    rw [ho]
    exact write.write (temp m x y) [tmp] rfl
  change execSliceCopyFromSlice (temp m x y) byteTy
    [(mutTy, .slicePtr dst 2), (sharedTy, .slicePtr (pointer m) 2)] .unit = _
  dsimp only [execSliceCopyFromSlice, mutTy, sharedTy]
  unfold valid at good
  rw [good, temp_slice fresh]
  change CoreCallOutcome.ofExcept
    (execPtrCopyNonoverlapping (temp m x y) byteTy (pointer m) dst 2) = _
  dsimp only [execPtrCopyNonoverlapping, pointer]
  rw [hw, hd]
  change CoreCallOutcome.ofExcept
    (if Nat.beq m.nextAllocId id &&
      !(Nat.ble 2 dst.offsetBytes.toNat || Nat.ble (dst.offsetBytes.toNat + 2) 0)
    then .error .undefined
    else match readBytes (temp m x y) (address m) 2 0 with
      | .error k => .error k
      | .ok bytes =>
        if anyByteHasProv bytes then .error .unsupported else
          match writeBytes (temp m x y) ⟨id, dst.offsetBytes.toNat⟩ 0 bytes with
          | .error k => .error k
          | .ok m' => .ok (.unit, m')) = _
  rw [neq, read]
  dsimp only
  rw [wrote]
  rfl

end Write
