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

public section

/-!
# Evaluators that return the frame unchanged (`Anneal.EquivV2.Relist`)

Some evaluators take the slots of the frame only to return them. Their result
for one frame is their result for another frame with the slots exchanged.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- Exchange the slots and the memory in the result of an operand. -/
@[expose] def relist {α β : Type} (ls : List LocalSlot) (m : MemoryState) :
    Except FaultKind (α × β × List LocalSlot × MemoryState) →
      Except FaultKind (α × β × List LocalSlot × MemoryState)
  | .ok (a, b, _, _) => .ok (a, b, ls, m)
  | .error k => .error k

/-- The pointer that a dereferenced slot holds. -/
@[expose] noncomputable def slotVal (m : MemoryState) (ty : MirTy) :
    LocalSlot → Except FaultKind (Option Val)
  | .immediate o => .ok o
  | .indirect mp => loadIndirectV2 m ty mp
  | _ => .error .undefined

section
variable (ls ρ : List LocalSlot) (m : MemoryState)

theorem readDerefSlice_slot (elem : MirTy) (slot : LocalSlot)
    (rest : List ProjectionElem) :
    readDerefSliceV2 ls m (.slice elem) slot rest =
      match slotVal m (.rawPtr .shared (.slice elem)) slot with
      | .error k => .error k
      | .ok o => readDerefSliceV2 ls m (.slice elem) (.immediate o) rest := by
  cases slot with
  | indirect mp =>
    unfold readDerefSliceV2 slotVal
    dsimp only
    cases loadIndirectV2 m (.rawPtr .shared (.slice elem)) mp <;> rfl
  | _ => rfl

theorem readDerefSlice_imm (elem : MirTy) (o : Option Val)
    (rest : List ProjectionElem) :
    readDerefSliceV2 ρ m (.slice elem) (.immediate o) rest =
      relist ρ m (readDerefSliceV2 ls m (.slice elem) (.immediate o) rest) := by
  unfold readDerefSliceV2
  cases o with
  | none => rfl
  | some v =>
    cases v with
    | slicePtr p len =>
      dsimp only
      cases sliceElemAddrV2 m elem p len.toNat rest with
      | error k => rfl
      | ok q =>
        exact match q with
        | (leafTy, aid, off) => by
          dsimp only
          exact match rest with
          | [] => by
            dsimp only
            cases loadPlaceLeafAtV2 m (.rawPtr .shared (.slice elem))
              [.deref] leafTy ⟨aid, off⟩ <;> rfl
          | [e] => by
            dsimp only
            cases loadIndirectV2 m leafTy ⟨aid, off⟩ <;> rfl
          | e :: e' :: es => by
            dsimp only
            cases loadPlaceLeafAtV2 m (.rawPtr .shared (.slice elem))
              (.deref :: e :: e' :: es) leafTy ⟨aid, off⟩ <;> rfl
    | _ => rfl

theorem readDerefSlice_relist (pt : MirTy) (slot : LocalSlot)
    (rest : List ProjectionElem) :
    readDerefSliceV2 ρ m pt slot rest =
      relist ρ m (readDerefSliceV2 ls m pt slot rest) := by
  cases pt with
  | slice elem =>
    rw [readDerefSlice_slot ls, readDerefSlice_slot ρ]
    cases slotVal m (.rawPtr .shared (.slice elem)) slot with
    | error k => rfl
    | ok o => exact readDerefSlice_imm ls ρ m elem o rest
  | _ => rfl

theorem readDerefProjected_slot {pt : MirTy} (hU : isUnsizedTy pt = false)
    (r : Bool) (slot : LocalSlot) (rest : List ProjectionElem) :
    readDerefProjectedV2 ls m r pt slot rest =
      match layoutOfTyV2 pt with
      | none => .error .unsupported
      | some _ =>
        match slotVal m (.rawPtr .shared pt) slot with
        | .error k => .error k
        | .ok o => readDerefProjectedV2 ls m r pt (.immediate o) rest := by
  unfold readDerefProjectedV2
  rw [hU]
  dsimp only
  cases layoutOfTyV2 pt with
  | none => rfl
  | some lay =>
    cases slot with
    | indirect mp =>
      unfold slotVal
      dsimp only
      cases loadIndirectV2 m (.rawPtr .shared pt) mp <;> rfl
    | _ => rfl

theorem readDerefProjected_imm {pt : MirTy} (hU : isUnsizedTy pt = false)
    (r : Bool) (o : Option Val) (rest : List ProjectionElem) :
    readDerefProjectedV2 ρ m r pt (.immediate o) rest =
      relist ρ m (readDerefProjectedV2 ls m r pt (.immediate o) rest) := by
  unfold readDerefProjectedV2
  rw [hU]
  dsimp only
  cases layoutOfTyV2 pt with
  | none => rfl
  | some ptLay =>
    dsimp only
    cases o with
    | none => rfl
    | some v =>
      cases v with
      | ptr pv =>
        dsimp only
        cases projectMemoryLayoutV2 pt rest with
        | error k =>
          dsimp only
          cases pv.allocId with
          | none => rfl
          | some aid =>
            dsimp only
            cases projectMemoryPlaceV2 m aid pv.offsetBytes.toNat pt []
              rest with
            | error k' => rfl
            | ok q =>
              exact match q with
              | (leafTy, off) => by
                dsimp only
                cases layoutOfTyV2 leafTy with
                | none => rfl
                | some leafLay =>
                  cases findAllocation aid m.allocations with
                  | none => rfl
                  | some a =>
                    dsimp only
                    cases (!isAligned a pv.offsetBytes.toNat ptLay.alignLog2 ||
                      (r && (!a.live ||
                        !isInBounds a pv.offsetBytes.toNat ptLay.size)) ||
                      (!r && Nat.blt 0 leafLay.size && !a.live) ||
                      !Nat.blt off (Nat.pow 2 64)) with
                    | true => rfl
                    | false =>
                      cases r with
                      | true =>
                        dsimp only
                        cases loadPlaceLeafAtV2 m (.rawPtr .shared pt)
                          (.deref :: rest) leafTy ⟨aid, off⟩ <;> rfl
                      | false =>
                        dsimp only
                        cases ((Nat.blt pv.offsetBytes.toNat off &&
                            !a.live) ||
                          (Nat.blt pv.offsetBytes.toNat off &&
                            !isInBounds a off leafLay.size)) with
                        | true => rfl
                        | false =>
                          cases loadPlaceLeafAtV2 m (.rawPtr .shared pt)
                            (.deref :: rest) leafTy ⟨aid, off⟩ <;> rfl
        | ok q =>
          exact match q with
          | (leafTy, subOff) => by
            dsimp only
            cases layoutOfTyV2 leafTy with
            | none => rfl
            | some leafLay =>
              dsimp only
              cases pv.allocId with
              | none =>
                dsimp only
                cases (!Nat.beq (Nat.mod pv.offsetBytes.toNat
                      (Nat.pow 2 ptLay.alignLog2)) 0 ||
                    (r && (Nat.beq pv.offsetBytes.toNat 0 ||
                      Nat.blt 0 ptLay.size)) ||
                    Nat.blt 0 subOff ||
                    (!Nat.blt (pv.offsetBytes.toNat + subOff) (Nat.pow 2 64) ||
                      Nat.beq (pv.offsetBytes.toNat + subOff) 0 ||
                      Nat.blt 0 leafLay.size)) with
                | true => rfl
                | false =>
                  cases decodeValV2 profileV2TargetEndian leafTy [] <;> rfl
              | some aid =>
                dsimp only
                cases findAllocation aid m.allocations with
                | none => rfl
                | some a =>
                  dsimp only
                  cases (!isAligned a pv.offsetBytes.toNat ptLay.alignLog2 ||
                    (r && (!a.live ||
                      !isInBounds a pv.offsetBytes.toNat ptLay.size)) ||
                    (!r && Nat.blt 0 leafLay.size && !a.live) ||
                    !Nat.blt (pv.offsetBytes.toNat + subOff)
                      (Nat.pow 2 64)) with
                  | true => rfl
                  | false =>
                    cases r with
                    | true =>
                      dsimp only
                      cases loadPlaceLeafAtV2 m (.rawPtr .shared pt)
                        (.deref :: rest) leafTy
                        ⟨aid, pv.offsetBytes.toNat + subOff⟩ <;> rfl
                    | false =>
                      dsimp only
                      cases ((Nat.blt 0 subOff && !a.live) ||
                        (Nat.blt 0 subOff &&
                          !isInBounds a pv.offsetBytes.toNat
                            (subOff + leafLay.size))) with
                      | true => rfl
                      | false =>
                        cases loadPlaceLeafAtV2 m (.rawPtr .shared pt)
                          (.deref :: rest) leafTy
                          ⟨aid, pv.offsetBytes.toNat + subOff⟩ <;> rfl
      | _ => rfl

theorem readDerefProjected_relist (r : Bool) (pt : MirTy) (slot : LocalSlot)
    (rest : List ProjectionElem) :
    readDerefProjectedV2 ρ m r pt slot rest =
      relist ρ m (readDerefProjectedV2 ls m r pt slot rest) := by
  cases hU : isUnsizedTy pt with
  | true =>
    unfold readDerefProjectedV2
    rw [hU]
    exact readDerefSlice_relist ls ρ m pt slot rest
  | false =>
    rw [readDerefProjected_slot ls m hU, readDerefProjected_slot ρ m hU]
    cases layoutOfTyV2 pt with
    | none => rfl
    | some lay =>
      dsimp only
      cases slotVal m (.rawPtr .shared pt) slot with
      | error k => rfl
      | ok o => exact readDerefProjected_imm ls ρ m hU r o rest

theorem readOptionTupleField_relist (lid lid' : LocalId) (baseTy : MirTy)
    (slot : LocalSlot) (info : List MirTy × Bool × FieldIdx × MirTy) :
    readOptionTupleFieldV2 ρ m false lid' baseTy slot info =
      relist ρ m (readOptionTupleFieldV2 ls m false lid baseTy slot info) := by
  exact match info with
  | (ts, nested, idx, fTy) => by
    unfold readOptionTupleFieldV2
    dsimp only
    cases baseTy with
    | option inner =>
      cases inner with
      | tuple parts =>
        dsimp only
        cases !MirTy.beq (.tuple parts) (.tuple ts) with
        | true => rfl
        | false =>
          cases optionTupleViewV2 ts nested idx slot with
          | none => rfl
          | some q =>
            exact match q with
            | (types, fs, pos) => by
              dsimp only
              cases Trusted.MirSemantics.getElem? types idx with
              | none => rfl
              | some ty =>
                dsimp only
                cases !MirTy.beq ty fTy with
                | true => rfl
                | false =>
                  cases Trusted.MirSemantics.getElem? fs pos with
                  | none => rfl
                  | some o => cases o <;> rfl
      | _ => rfl
    | _ => rfl

end

end Anneal.EquivV2
