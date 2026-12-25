-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirSymExec.V2.Program.Tree

public section

/-!
# Statement specialization

For a binary operation we ask Lean to reduce the two operand reads,
including moves out of tuples. We leave one equation on the resulting
scalars. This keeps the full MIR evaluator out of arithmetic proofs.
-/

namespace Anneal.MirSymExec.V2.ProgramExec

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp

abbrev RvResult := Except FaultKind (Val × List LocalSlot × MemoryState)

/-- Arithmetic expressions retain the target width. The equation emitted by
`binary` checks the exact value, its overflow flag and all input constraints
before the result is usable. -/
@[expose] noncomputable def scalarResult (w : IntWidth) (n : Nat) : Val :=
  .scalar ⟨w, false, BitVec.ofNat 128 (HMod.hMod n (intWidthModulus w))⟩

@[expose] noncomputable def checked (w : IntWidth) (n : Nat) : Val :=
  .tuple [scalarResult w n, .bool (decide (intWidthModulus w ≤ n))]

@[expose] noncomputable def binaryValue :
    BinOp → Val → Val → Option Val
  | .offset, _, _ => none
  -- Rust permits a signed shift count on an unsigned value. The exact
  -- evaluation obligation below also checks the count's decoding.
  | .shl, .scalar a, .scalar b =>
    if a.signed then none else
    some (scalarResult a.width
      (Nat.shiftLeft a.bits.toNat (Nat.mod b.bits.toNat a.width.bitWidth)))
  | .shr, .scalar a, .scalar b =>
    if a.signed then none else
    some (scalarResult a.width
      (Nat.shiftRight a.bits.toNat (Nat.mod b.bits.toNat a.width.bitWidth)))
  | op, .scalar a, .scalar b =>
    let x := a.bits.toNat
    let y := b.bits.toNat
    if a.signed || b.signed then none else
    match op with
    | .addWithOverflow => some (checked a.width (x + y))
    | .subWithOverflow =>
      some (.tuple [scalarResult a.width (intWidthModulus a.width + x - y),
        .bool (decide (x < y))])
    | .mulWithOverflow => some (checked a.width (x * y))
    | .add => some (scalarResult a.width (x + y))
    | .mul => some (scalarResult a.width (x * y))
    | .bitAnd => some (scalarResult a.width (Nat.land x y))
    | .bitOr => some (scalarResult a.width (Nat.lor x y))
    | .div => some (scalarResult a.width (Nat.div x y))
    | .eq => some (.bool (decide (x = y)))
    | .lt => some (.bool (decide (x < y)))
    | .gt => some (.bool (decide (y < x)))
    | .le => some (.bool (decide (x ≤ y)))
    | .ge => some (.bool (decide (y ≤ x)))
    | _ => none
  | _, _, _ => none

@[expose] noncomputable def binary (tys : List MirTy) (ls : List LocalSlot)
    (m : MemoryState) (op : BinOp) (lhs rhs : Operand) : Plan RvResult :=
  match evalPrimitiveOperandV2 tys ls m lhs with
  | .error _ => .stuck
  | .ok (a, ls₁, m₁) =>
    match evalPrimitiveOperandV2 tys ls₁ m₁ rhs with
    | .error _ => .stuck
    | .ok (b, ls₂, m₂) =>
      match binaryValue op a b with
      | some v =>
        .require (evalBinOp op a b = .ok v) (.leaf (.ok (v, ls₂, m₂)))
      | none => .stuck

theorem binary_sound (tys : List MirTy) (ls : List LocalSlot)
    (m : MemoryState) (op : BinOp) (lhs rhs : Operand)
    (ty : MirTy) (vt : List VTableDesc) :
    (binary tys ls m op lhs rhs).Represents
      (evalRvalueV2 tys ls m ty (.binaryOp op lhs rhs) vt) := by
  unfold binary
  cases ha : evalPrimitiveOperandV2 tys ls m lhs with
  | error _ => exact Plan.represents_stuck _
  | ok a =>
    let ⟨a, ls₁, m₁⟩ := a
    dsimp only
    cases hb : evalPrimitiveOperandV2 tys ls₁ m₁ rhs with
    | error _ => exact Plan.represents_stuck _
    | ok b =>
      let ⟨b, ls₂, m₂⟩ := b
      dsimp only
      cases hv : binaryValue op a b with
      | none => exact Plan.represents_stuck _
      | some v =>
        apply Plan.represents_require
        intro h
        cases op with
        | offset => cases hv
        | _ =>
          simp only [evalRvalueV2, ha, hb, h]
          exact Plan.represents_leaf _

/-- Writes to immediate slots only. All other destinations require their
own proof, including writes to locals that a borrow has spilled. -/
@[expose] noncomputable def write (ls : List LocalSlot) (m : MemoryState)
    (id : LocalId) (ty : MirTy) (v : Val) :
    Plan (Except FaultKind (List LocalSlot × MemoryState)) :=
  match Trusted.MirSemantics.getElem? ls id with
  | some (.immediate _) =>
    match Trusted.MirSemantics.setElem? ls id (.immediate (some v)) with
    | none => .stuck
    | some ls' =>
      .require (checkValV2 v ty = true) (.leaf (.ok (ls', m)))
  | _ => .stuck

theorem write_sound (ls : List LocalSlot) (m : MemoryState)
    (id : LocalId) (ty : MirTy) (v : Val) :
    (write ls m id ty v).Represents
      (writePlaceDestV2 ls m (.local id) ty v) := by
  unfold write
  cases he : Trusted.MirSemantics.getElem? ls id with
  | none => exact Plan.represents_stuck _
  | some sl =>
    cases sl with
    | immediate _ =>
      dsimp only
      cases hs : Trusted.MirSemantics.setElem? ls id (.immediate (some v)) with
      | none => exact Plan.represents_stuck _
      | some _ =>
        apply Plan.represents_require
        intro h
        dsimp only [writePlaceDestV2]
        rw [h, ite_bool_false (b := !true) rfl, he]
        dsimp only
        rw [hs]
        exact Plan.represents_leaf _
    | _ => exact Plan.represents_stuck _

@[expose] noncomputable def assign (b : Body) (f : FrameState)
    (m : MemoryState) (cm : CallerMemory) (id : LocalId) (rv : Rvalue)
    (rhs : MirTy → Plan RvResult) : Plan Transition :=
  match placeStaticTyV2 b.locals ⟨id, []⟩ with
  | none => .stuck
  | some ty =>
    (rhs ty).bind (fun res =>
      match res with
      | .error _ => .stuck
      | .ok (v, ls, m₁) =>
        (write ls m₁ id ty v).bind (fun w =>
          match w with
          | .error _ => .stuck
          | .ok (ls', m₂) =>
            match checkAssignCopyHazardV2 b.locals f.locals m (.local id)
                ty rv with
            | .error _ => .stuck
            | .ok () =>
              .leaf (.step (stateV2
                { f with stmtIdx := f.stmtIdx + 1, locals := ls' } cm m₂))))

theorem assign_sound (b : Body) (f : FrameState)
    (m : MemoryState) (cm : CallerMemory) (id : LocalId) (rv : Rvalue)
    (rhs : MirTy → Plan RvResult)
    (h : ∀ ty, (rhs ty).Represents
      (evalRvalueV2 b.locals f.locals m ty rv b.vtables)) :
    (assign b f m cm id rv rhs).Represents
      (evalStatementV2 b f m cm (.assign ⟨id, []⟩ rv)) := by
  unfold assign
  cases ht : placeStaticTyV2 b.locals ⟨id, []⟩ with
  | none => exact Plan.represents_stuck _
  | some ty =>
    apply Plan.represents_bind (h ty)
    cases hr : evalRvalueV2 b.locals f.locals m ty rv b.vtables with
    | error _ => exact Plan.represents_stuck _
    | ok r =>
      let ⟨v, ls, m₁⟩ := r
      apply Plan.represents_bind (write_sound ls m₁ id ty v)
      cases hw : writePlaceDestV2 ls m₁ (.local id) ty v with
      | error _ => exact Plan.represents_stuck _
      | ok w =>
        let ⟨ls', m₂⟩ := w
        dsimp only
        cases hc : checkAssignCopyHazardV2 b.locals f.locals m (.local id)
            ty rv with
        | error _ => exact Plan.represents_stuck _
        | ok u =>
          cases u
          rw [evalStatementV2_assign_local_frame ht hr hw hc]
          exact Plan.represents_leaf _

end Anneal.MirSymExec.V2.ProgramExec
