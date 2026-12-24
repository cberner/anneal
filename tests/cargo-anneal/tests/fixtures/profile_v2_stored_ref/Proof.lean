-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Data.List.Lemmas
import Spec
import Expected
import Anneal.MirWp.V2Memory.RefHolder
import Anneal.MirWp.V2ReturnMem
import Anneal.MirWp.V2StepShield

/-!
# A Function That Stores a Reference in the Memory of Its Caller

The claim about the crate has two parts: `set` has no undefined behavior, and
its caller can use the reference that it finds in `slot` afterwards
(`LeavesCallersSafeV2`). Both hold for every valid call, whatever else is in the
memory of the caller.
-/

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

private abbrev u8 : MirTy := .int .i8 false
private abbrev byteRef : MirTy := .ref .shared u8
private abbrev ptr (id : Option AllocId) (off : UInt64) : PtrVal :=
  ⟨id, off, .isize⟩

private theorem both {a b : Bool} (h : (a && b) = true) :
    a = true ∧ b = true := by
  cases a with
  | true => exact ⟨rfl, h⟩
  | false => cases h

private theorem byte_ref {v : Val} (h : checkValV2 v byteRef = true) :
    ∃ id off, v = .ptr (ptr id off) := by
  cases v with
  | ptr p =>
    let ⟨id, off, width⟩ := p
    cases width with
    | isize => exact ⟨id, off, rfl⟩
    | _ => cases h
  | boxPtr _ o => cases o <;> cases h
  | optionVal o => cases o <;> cases h
  | _ => cases h

private theorem slot_ref {v : Val} (h : checkValV2 v (.ref .mut byteRef) = true) :
    ∃ p : PtrVal, v = .ptr p := by
  cases v with
  | ptr p => exact ⟨p, rfl⟩
  | boxPtr _ o => cases o <;> cases h
  | optionVal o => cases o <;> cases h
  | _ => cases h

/-- A valid `&u8` points into a live allocation. -/
private theorem byte_live {m : MemoryState} {p : PtrVal}
    (h : refValidInMem m .shared u8 (.ptr p) = .ok ()) :
    ∃ t a, p.allocId = some t ∧ findAllocation t m.allocations = some a ∧
      a.live = true := by
  unfold refValidInMem at h
  dsimp only [isSupportedV2PointeeTy, isSizedNoRefV2Ty, isSupportedV2DataTy,
    isOverflowPairTy, isSupportedScalarOrUnitTy, isHeapHandleTyV2,
    Mutability.beq] at h
  rw [show layoutOfTyV2 u8 = some ⟨1, 0⟩ from rfl] at h
  dsimp only at h
  cases hA : p.allocId with
  | none =>
    rw [hA] at h
    dsimp only at h
    rw [show (Nat.beq p.offsetBytes.toNat 0 || Nat.blt 0 1) = true from
      Bool.or_true _] at h
    cases h
  | some t =>
    rw [hA] at h
    dsimp only at h
    cases hF : findAllocation t m.allocations with
    | none => rw [hF] at h; cases h
    | some a =>
      rw [hF] at h
      dsimp only at h
      cases hL : a.live with
      | false => rw [hL] at h; cases h
      | true => exact ⟨t, a, rfl, hF, hL⟩

private abbrev iv (v : Val) : LocalSlot := .immediate (some v)

/-- The bytes of `byte` in memory. -/
private noncomputable abbrev ptrBytes (byte : PtrVal) : List AllocByte :=
  (encodeUInt profileV2TargetEndian 8 byte.offsetBytes.toNat).map
    (fun b => .init b byte.allocId)

/-- Every byte of `byte` in memory has the provenance of `byte`. -/
private theorem ptrBytes_prov {byte : PtrVal} {x : UInt8} {aid : AllocId}
    {bs : List UInt8}
    (h : AllocByte.init x (some aid) ∈ bs.map (fun b => .init b byte.allocId)) :
    byte.allocId = some aid := by
  induction bs with
  | nil => cases h
  | cons b bs ih =>
    have h : AllocByte.init x (some aid) ∈
      .init b byte.allocId :: bs.map (fun b => .init b byte.allocId) := h
    cases List.mem_cons.mp h with
    | inl hEq => injection hEq with _ hProv; exact hProv.symm
    | inr h => exact ih h

/-- `m` after a store of `byte` at the offset `off` in its allocation `a`. -/
private noncomputable abbrev stored (m : MemoryState) (a : Allocation) (off : Nat)
    (byte : PtrVal) : MemoryState :=
  let bytes := a.bytes.take off ++ ptrBytes byte ++
    a.bytes.drop (off + (ptrBytes byte).length)
  { m with allocations := replaceAllocation { a with bytes } m.allocations }

/-- A valid `&mut &u8` leads to eight bytes that a store may replace. -/
private theorem store_ok {m : MemoryState} {slot : PtrVal}
    (id : Option AllocId) (off : UInt64)
    (h : refValidInMem m .mut byteRef (.ptr slot) = .ok ()) :
    ∃ s a, slot.allocId = some s ∧ findAllocation s m.allocations = some a ∧
      a.live = true ∧ a.mutability = .mut ∧
      storeIndirectV2 m byteRef ⟨s, slot.offsetBytes.toNat⟩
          (.ptr (ptr id off)) =
        .ok (stored m a slot.offsetBytes.toNat (ptr id off)) := by
  have h : refHolderValidV2 m .mut byteRef slot = .ok () := h
  let ⟨_, s, v, hLoad, _⟩ := refHolderValidV2_inv h
  let ⟨lay, a, hLay, hAid, hFind, hBounds, _⟩ := loadRefHolderV2_inv hLoad
  cases (show some (⟨8, 3⟩ : LayoutData) = some lay from hLay)
  cases hLive : a.live with
  | false => rw [hLive] at hBounds; cases hBounds
  | true =>
    cases hIn : isInBounds a slot.offsetBytes.toNat 8 with
    | false => rw [hLive, hIn] at hBounds; cases hBounds
    | true =>
      cases hAl : isAligned a slot.offsetBytes.toNat 3 with
      | false => rw [hLive, hIn, hAl] at hBounds; cases hBounds
      | true =>
        cases hMut : a.mutability with
        | shared => rw [hLive, hIn, hAl, hMut] at hBounds; cases hBounds
        | «mut» =>
          exact ⟨s, a, hAid, hFind, hLive, hMut,
            writeBytes_nonempty_ok_of_alloc (bytes := ptrBytes (ptr id off))
              (place := ⟨s, slot.offsetBytes.toNat⟩) (alignLog2 := 3)
              rfl hFind hLive hMut hIn hAl⟩

private theorem valid_of_list {m : MemoryState} {mu : Mutability} {pt : MirTy}
    {p : PtrVal} (h : refsValidInMem m (.ref mu pt) (.ptr p) = true) :
    refValidInMem m mu pt (.ptr p) = .ok () := by
  change (match refValidInMem m mu pt (.ptr p) with
    | .ok () => true | .error _ => false) = true at h
  cases hR : refValidInMem m mu pt (.ptr p) with
  | ok _ => rfl
  | error _ => rw [hR] at h; cases h

/-- Every valid call has the arguments of `set`, and both are valid. -/
private theorem args_of_valid {q : Query}
    (h : ValidEntryArgsV2 Captured.body_0 q) :
    ∃ slot id off, q.args = [.ptr slot, .ptr (ptr id off)] ∧
      refValidInMem (entryMemoryWithCaller q.callerMem) .mut byteRef
        (.ptr slot) = .ok () ∧
      refValidInMem (entryMemoryWithCaller q.callerMem) .shared u8
        (.ptr (ptr id off)) = .ok () := by
  let ⟨_, hArgs, hRefs, _, _⟩ := h
  cases hQ : q.args with
  | nil => rw [hQ] at hArgs; cases hArgs
  | cons v rest =>
    cases rest with
    | nil => rw [hQ] at hArgs; cases (both hArgs).2
    | cons w rest =>
      cases rest with
      | cons _ _ =>
        rw [hQ] at hArgs
        cases (both (both hArgs).2).2
      | nil =>
        rw [hQ] at hArgs hRefs
        let ⟨slot, hv⟩ := slot_ref (both hArgs).1
        let ⟨id, off, hw⟩ := byte_ref (both (both hArgs).2).1
        subst hv hw
        exact ⟨slot, id, off, rfl, valid_of_list (both hRefs).1,
          valid_of_list (both (both hRefs).2).1⟩

private noncomputable abbrev prog : Program :=
  entryProgForBody Captured.program 0

/-- Every valid call returns, and leaves its caller safe. -/
private theorem set_ok (q : Query) (h : ValidEntryArgsV2 Captured.body_0 q) :
    ∃ cm, SatisfiesPostV2 prog q (fun out => out = .returned ⟨.unit, cm⟩) ∧
      BehaviorV2 prog q (.returned ⟨.unit, cm⟩) ∧
      leavesUsablePtrsV2 q.callerMem cm = true := by
  have init := BodyCtx.initStateV2_ok_frameV2
    ⟨Captured.program, 0, Captured.body_0⟩ rfl (by decide) h
  let ⟨slot, id, off, hQ, hSlot, hByte⟩ := args_of_valid h
  let ⟨s, a, hAid, hFind, hLive, hMut, hStore⟩ := store_ok id off hSlot
  let ⟨t, b, hByteId, hByteFind, hByteLive⟩ := byte_live hByte
  rw [hQ] at init
  let m₀ := entryMemoryWithCaller q.callerMem
  let m₁ := stored m₀ a slot.offsetBytes.toNat (ptr id off)
  let locals (l : LocalSlot) : List LocalSlot :=
    [iv .unit, iv (.ptr slot), iv (.ptr (ptr id off)), l]
  let st (k : Nat) (m : MemoryState) (l : LocalSlot) :=
    stateV2 (frameV2 0 0 k (locals l)) q.callerMem m
  have ids : ∀ x, x ∈ m₁.allocations →
      x.allocId ∈ allocIdsOf q.callerMem.allocations :=
    storeIndirectV2_allocIds hStore fun _ hx => mem_allocIdsOf hx
  let cm := extractCallerMemory q.callerMem m₁
  have run : RunsV2 prog (fun out => out = .returned ⟨.unit, cm⟩) (st 0 m₀ .dead) := by
    refine runsV2_step (s' := st 1 m₀ (.immediate none)) rfl ?_
    refine runsV2_step (s' := st 2 m₀ (iv (.ptr (ptr id off)))) ?_ ?_
    · have copy : evalRvalueV2 Captured.body_0.locals (locals (.immediate none)) m₀
          byteRef (.useRetag (.copy ⟨2, []⟩)) Captured.body_0.vtables =
          .ok (.ptr (ptr id off), locals (.immediate none), m₀) := by
        change (if !(refsValidInMem m₀ byteRef (.ptr (ptr id off))) then
          Except.error FaultKind.undefined
          else .ok (Val.ptr (ptr id off), locals (.immediate none), m₀)) = _
        rw [refsValidInMem_of_refValid hByte]; rfl
      exact evalStepV2_assign_local (body := Captured.body_0) rfl rfl rfl rfl
        copy rfl
    refine runsV2_step (s' := st 3 m₁ (.immediate none)) ?_ ?_
    · rw [evalStepV2_stmt (body := Captured.body_0) rfl rfl rfl]
      unfold evalStatementV2
      dsimp only
      rw [show placeStaticTyV2 Captured.body_0.locals ⟨1, [.deref]⟩ =
        some byteRef from rfl]
      dsimp only
      rw [show resolvePlaceDestV2 Captured.body_0.locals (locals (iv (.ptr (ptr id off))))
        m₀ ⟨1, [.deref]⟩ byteRef = .ok (.deref byteRef ⟨8, 3⟩ slot) from rfl]
      dsimp only
      have move : evalRvalueV2 Captured.body_0.locals (locals (iv (.ptr (ptr id off)))) m₀
          byteRef (.useRetag (.move ⟨3, []⟩)) Captured.body_0.vtables =
          .ok (.ptr (ptr id off), locals (.immediate none), m₀) := by
        change (if !(refsValidInMem m₀ byteRef (.ptr (ptr id off))) then
          Except.error FaultKind.undefined
          else .ok (Val.ptr (ptr id off), locals (.immediate none), m₀)) = _
        rw [refsValidInMem_of_refValid hByte]; rfl
      rw [move]
      dsimp only
      rw [writePlaceDestV2_deref_ok rfl hAid hFind hLive hMut hStore]
      rfl
    refine runsV2_step (s' := st 4 m₁ .dead) rfl ?_
    refine runsV2_step (s' := st 5 m₁ .dead) rfl ?_
    refine runsV2_done ?_ rfl
    change evalStepV2 prog (st 5 m₁ .dead) =
      .done (.returned ⟨.unit, extractCallerMemory q.callerMem m₁⟩)
    rw [← extractReturnMemoryV2_of_sub (locals .dead) ids]
    exact evalStepV2_return_ok (body := Captured.body_0) rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl
  have start : initStateV2 prog q = .ok (st 0 m₀ .dead) := init
  let ⟨fuel, exec⟩ := execProgV2_of_runsV2 start run
  let ⟨post, _, out, hOut, hEq⟩ := wellFormed_and_spec_of_execV2_base prog q fuel _ exec
  subst hEq
  refine ⟨cm, post, hOut, leavesUsablePtrsV2_store h.1 (a := a) ?_ rfl ?_⟩
  · rw [findAllocation_allocId_eq hFind]; exact hFind
  · intro x aid hx
    have hProv := ptrBytes_prov (byte := ptr id off) hx
    rw [hByteId] at hProv
    cases hProv
    exact ⟨b, hByteFind, hByteLive⟩

theorem set_verified : ProgramVerifiedV2 Captured.program Spec.specs := by
  refine ⟨rfl, rfl, rfl, rfl, by decide, ?_, ?_⟩
  · intro defId b hb
    cases defId with
    | succ _ => cases hb
    | zero =>
      cases hb
      exact ⟨rfl, by decide, fun q hq _ =>
        let ⟨_, post, _⟩ := set_ok q hq
        post.1⟩
  · exact ⟨_, rfl, rfl, fun q hq =>
      let ⟨cm, _, behavior, _⟩ := set_ok q hq
      ⟨cm, behavior⟩⟩

theorem set_leaves_caller_safe :
    LeavesCallersSafeV2 Captured.program Spec.specs.safety := by
  intro defId b hb _
  cases defId with
  | succ _ => cases hb
  | zero =>
    cases hb
    intro q hq _ out hOut
    let ⟨_, post, _, safe⟩ := set_ok q hq
    rw [post.2 out hOut]
    exact safe

theorem verify : Expected.claim :=
  ⟨rfl, set_verified, set_leaves_caller_safe⟩

end Proof
