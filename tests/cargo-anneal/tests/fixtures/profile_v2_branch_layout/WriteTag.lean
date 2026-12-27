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

theorem address_of {ts : List MirTy} {ls : List LocalSlot}
    {m : MemoryState} {id : LocalId} {vt : List VTableDesc}
    {p : PtrVal} {n : UInt64}
    (hv : valid m p n)
    (ty : Trusted.MirSemantics.getElem? ts id = some mutTy)
    (slot : Trusted.MirSemantics.getElem? ls id =
      some (.immediate (some (.slicePtr p n)))) :
    evalRvalueV2 ts ls m (.rawPtr .shared (.slice byteTy))
      (.fakeAddressOf ⟨id, [.deref]⟩) vt =
      .ok (.slicePtr p n, ls, m) := by
  dsimp only [evalRvalueV2, evalFakeAddressOfRvalueV2]
  rw [ty, slot]
  change (match refValidInMem m .mut (.slice byteTy) (.slicePtr p n) with
    | .error k => Except.error k
    | .ok () => .ok (Val.slicePtr p n, ls, m)) = _
  unfold valid at hv
  rw [hv]

private theorem first_byte {m : MemoryState} {p : PtrVal} {n : UInt64}
    {id : AllocId} (hv : valid m p n) (aid : p.allocId = some id)
    (pos : 0 < n.toNat) :
    sliceElemAddrV2 m byteTy p n.toNat [.constantIndex 0 1 false] =
      .ok (byteTy, id, p.offsetBytes.toNat) := by
  let ⟨_, _, _, full⟩ :=
    sliceFromRawPartsCheck_u8_inv (sliceCheck_of_refValidInMem hv)
  let ⟨a, get, live, bound, _⟩ := full id aid
  have ok : isInBounds a p.offsetBytes.toNat 1 = true :=
    Nat.ble_eq_true_of_le (Nat.le_trans (Nat.add_le_add_left pos _) bound)
  have start : constantIndexOffset n.toNat 0 1 false = .ok 0 := by
    unfold constantIndexOffset
    rw [Nat.ble_eq_true_of_le (show 1 ≤ n.toNat from pos), nat_blt_true pos]
    rfl
  dsimp only [sliceElemAddrV2]
  rw [start, aid]
  change (match findAllocation id m.allocations with
    | none => Except.error FaultKind.undefined
    | some b =>
      if !b.live || !isInBounds b p.offsetBytes.toNat 1 ||
        !isAligned b p.offsetBytes.toNat 0 then .error .undefined
      else .ok (byteTy, id, p.offsetBytes.toNat)) = _
  rw [get]
  dsimp only
  rw [live, ok, isAligned_zero]
  rfl

private theorem store_tag {cm before after : CallerMemory} {p : PtrVal}
    {n : UInt64} {id : AllocId} {tag : BitVec 8} {ls : List LocalSlot}
    (hv : valid (heap cm before) p n)
    (hw : Written cm before after p n id 0 [tag]) :
    writePlaceDestV2 ls (heap cm before)
      (.derefSlice byteTy id p.offsetBytes.toNat) byteTy (byteVal tag) =
      .ok (ls, heap cm after) := by
  let m := heap cm before
  let ⟨_, _, _, full⟩ :=
    sliceFromRawPartsCheck_u8_inv (sliceCheck_of_refValidInMem hv)
  let ⟨a, get, live, _⟩ := full id hw.alloc
  have store : storeIndirectV2 m byteTy ⟨id, p.offsetBytes.toNat⟩ (byteVal tag) =
      .ok (heap cm after) := by
    unfold storeIndirectV2
    rw [show layoutOfTyV2 byteTy = some ⟨1, 0⟩ from rfl]
    dsimp only
    rw [encode_byte]
    exact hw.direct
  unfold writePlaceDestV2
  rw [byte_ok]
  dsimp only
  rw [get]
  dsimp only
  unfold m at store
  rw [live, store]
  rfl

theorem tag_step {prog : Program} {body : Body} {bb : BasicBlock}
    {b idx : Nat} {ls : List LocalSlot} {rv : Rvalue}
    {cm after : CallerMemory} {p : PtrVal} {n : UInt64}
    {id : AllocId} {tag : BitVec 8}
    (hv : valid (heap cm cm) p n) (pos : 0 < n.toNat)
    (hw : Written cm cm after p n id 0 [tag])
    (bodyEq : Trusted.MirSemantics.getElem? prog.bodies 0 = some body)
    (blockEq : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (step : Trusted.MirSemantics.getElem? bb.statements 0 =
      some (.assign ⟨1, [.deref, .index idx]⟩ rv))
    (ty : Trusted.MirSemantics.getElem? body.locals 1 = some mutTy)
    (placeTy : placeStaticTyV2 body.locals ⟨1, [.deref, .index idx]⟩ =
      some byteTy)
    (slot : Trusted.MirSemantics.getElem? ls 1 =
      some (.immediate (some (.slicePtr p n))))
    (index : readIndexLocalV2 body.locals ls (heap cm cm) idx = .ok 0)
    (value : evalRvalueV2 body.locals ls (heap cm cm) byteTy rv body.vtables =
      .ok (byteVal tag, ls, heap cm cm))
    (safe : checkAssignCopyHazardV2 body.locals ls (heap cm cm)
      (.derefSlice byteTy id p.offsetBytes.toNat) byteTy rv = .ok ()) :
    evalStepV2 prog (stateV2 (frameV2 0 b 0 ls) cm (heap cm cm)) =
      .step (stateV2 (frameV2 0 b 1 ls) cm (heap cm after)) := by
  have dest : resolvePlaceDestV2 body.locals ls (heap cm cm)
      ⟨1, [.deref, .index idx]⟩ byteTy =
      .ok (.derefSlice byteTy id p.offsetBytes.toNat) := by
    dsimp only [resolvePlaceDestV2, resolveIndexProjsV2, consResolvedProjV2]
    rw [index]
    dsimp only
    rw [ty, slot]
    dsimp only [mutTy]
    rw [first_byte hv hw.alloc pos]
    rfl
  rw [evalStepV2_stmt bodyEq blockEq step]
  dsimp only [evalStatementV2, frameV2]
  rw [placeTy]
  dsimp only
  rw [dest]
  dsimp only
  rw [value]
  dsimp only
  rw [store_tag hv hw]
  dsimp only
  rw [safe]

abbrev countPtr (p : PtrVal) : PtrVal :=
  ⟨p.allocId, UInt64.ofNat (p.offsetBytes.toNat + 2), p.width⟩

noncomputable def sub (m : MemoryState) (p : PtrVal) (n : UInt64) :=
  execCoreCallOpWithMemOutcome m (.sliceIndexRange .mut byteTy)
    [(mutTy, .slicePtr p n), (.range sizeTy, .range 2 4)] mutTy

theorem short {m : MemoryState} {p : PtrVal} {n : UInt64}
    (hv : valid m p n) (h : ¬4 ≤ n.toNat) : sub m p n = .panicked := by
  have small : Nat.ble 4 n.toNat = false := by
    cases e : Nat.ble 4 n.toNat with
    | true => exact False.elim (h (Nat.le_of_ble_eq_true e))
    | false => rfl
  change execSliceSubsliceOutcome m .mut .mut byteTy p n 2 4 = _
  unfold execSliceSubsliceOutcome
  unfold valid at hv
  rw [hv]
  dsimp only
  rw [small]
  rfl

theorem count_field {cm before : CallerMemory} {p : PtrVal} {n : UInt64}
    (hc : Same cm before) (hv : valid (heap cm before) p n)
    (room : 4 ≤ n.toNat) :
    let m := heap cm before
    sub m p n = .ok (.slicePtr (countPtr p) 2) m ∧
      valid m (countPtr p) 2 ∧
      (countPtr p).offsetBytes.toNat = p.offsetBytes.toNat + 2 := by
  intro m
  have check := sliceCheck_of_refValidInMem hv
  let ⟨_, _, empty, full⟩ := sliceFromRawPartsCheck_u8_inv check
  have small : p.offsetBytes.toNat + 2 < Nat.pow 2 64 := by
    cases aid : p.allocId with
    | none =>
      rw [(empty aid).2] at room
      cases room
    | some id =>
      let ⟨a, get, _, len, _⟩ := full id aid
      exact Nat.lt_of_le_of_lt (Nat.le_trans
        (Nat.add_le_add_left (Nat.le_trans (by decide : 2 ≤ 4) room) _) len)
        (allocIdsValid_bytes_lt hc.1 (findAllocation_mem get))
  have ok := sliceFromRawPartsCheck_u8_to_subslice 2 2
    (outMut := Mutability.beq .mut .mut) (fun h => h) check room small
  refine ⟨?_, refValidInMem_of_sliceCheck ok, toNat_uint64_ofNat_lt small⟩
  change execSliceSubsliceOutcome m .mut .mut byteTy p n 2 4 = _
  unfold execSliceSubsliceOutcome
  have good : refValidInMem m .mut (.slice byteTy) (.slicePtr p n) =
      .ok () := hv
  rw [ite_bool_false (b := !(isSizedNoRefV2Ty byteTy || isSharedRecord byteTy &&
    Mutability.beq .mut .shared && Mutability.beq .mut .shared)) rfl,
    ite_bool_false (b := Mutability.beq .mut .shared &&
      Mutability.beq .mut .mut) rfl, good]
  dsimp only
  rw [Nat.ble_eq_true_of_le room,
    show layoutOfTyV2 byteTy = some ⟨1, 0⟩ from rfl]
  dsimp only
  rw [ptrAddInMem_u8_of_sliceCheck 2 (m := m) check
    (Nat.le_trans (by decide : 2 ≤ 4) room)]
  rfl

end Write
