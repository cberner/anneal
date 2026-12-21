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
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.MirSymExec.V2.BinTreeLocals
public import Anneal.MirSymExec.V2.Values
public import Anneal.MirSymExec.V2.Exec.AstHelpers
public import Anneal.MirSymExec.V2.Exec.Eval

public section

/-!
# Reasons for Unsupported Statements (`Anneal.MirSymExec.V2.Exec.Why`)

When `symEvalOperandWithTreesV2` or `symEvalRvalueWithTreesV2` returns `none`,
the stepper calls the functions here to say why. They repeat the evaluators'
checks in the same order and report the first one that fails as a `SymWhyV2`.

They are diagnostics only: the stepper calls them after the evaluator has
already failed, so their result ends up in a `SymErrV2` and never in a
`SymTreeV2`. No soundness theorem depends on them, and a reason that is less
precise than it could be cannot make a proof succeed.
-/

namespace Anneal.MirSymExec.V2

open Trusted.MirAst Trusted.MirSemantics Anneal.SccSharding

/-- Why an assignment to local `lid` was refused before evaluating its
rvalue: the destination slot is dead, or the copy-hazard check
`symAssignHazardSafe` failed. Each slot constructor has its own case, so
`dsimp` reduces it to a single reason once the slot is known. -/
@[expose, simp] def symWhyAssignV2 (dstSlot : SymSlotV2) (lid : LocalId) :
    SymWhyV2 :=
  match dstSlot with
  | .dead => .dstNotImmediate lid
  | .uninit _ => .assignHazard lid
  | .val _ => .assignHazard lid
  | .partialTuple _ => .assignHazard lid

/-- Why local `lid` cannot be read whole from local slots `slotsT`, or
`none` if it holds a value of a type the executor reads. -/
@[expose] noncomputable def symWhyLocalV2 (localsT : BinTree MirTy)
    (slotsT : BinTree SymSlotV2) (lid : LocalId) : Option SymOperandWhyV2 :=
  match binTreeGet? localsT lid with
  | none => some (.unknownLocal lid)
  | some ty =>
    match binTreeGet? slotsT lid with
    | none => some (.unknownLocal lid)
    | some .dead => some (.localDead lid)
    | some (.uninit _) => some (.localUninit lid)
    | some (.partialTuple _) => some (.localPartiallyMoved lid)
    | some (.val _) =>
      if isSupportedV2LocalTy ty then none else some (.localTy lid ty)

/-- Why `symEvalOperandWithTreesV2` returned `none` for `op`. A place with
projections reports the base local's state when that is the cause, and
`.projection` otherwise. -/
@[expose] noncomputable def symWhyOperandV2 (localsT : BinTree MirTy)
    (slotsT : BinTree SymSlotV2) : Operand → SymOperandWhyV2
  | .constant c => .constant c
  | .copy p | .move p =>
    match p.projection with
    | [] =>
      match symWhyLocalV2 localsT slotsT p.localId with
      | some why => why
      | none => .projection p
    | _ :: _ =>
      match binTreeGet? localsT p.localId with
      | none => .unknownLocal p.localId
      | some _ =>
        match binTreeGet? slotsT p.localId with
        | none => .unknownLocal p.localId
        | some .dead => .localDead p.localId
        | some (.uninit _) => .localUninit p.localId
        | some (.val _) | some (.partialTuple _) => .projection p

/-- Read `ops` left to right as `symEvalOperandsWithTreesV2` does, threading
moves through the slots. Returns the types read so far and, if an operand
fails, that operand with its reason. -/
@[expose] noncomputable def symWhyOperandsV2 (localsT : BinTree MirTy)
    (mem : SymMemV2) :
    BinTree SymSlotV2 → List Operand → List MirTy × Option SymWhyV2
  | _, [] => ([], none)
  | slotsT, op :: rest =>
    match symEvalOperandWithTreesV2 localsT slotsT mem op with
    | none => ([], some (.operand op (symWhyOperandV2 localsT slotsT op)))
    | some (ty, _, slots1, _) =>
      let (tys, why) := symWhyOperandsV2 localsT mem slots1 rest
      (ty :: tys, why)

/-- Why `symEvalOperandsWithTreesV2` returned `none` for call arguments
`args`: the first argument that cannot be read. -/
@[expose] noncomputable def symWhyArgsV2 (localsT : BinTree MirTy)
    (mem : SymMemV2) (slotsT : BinTree SymSlotV2) (args : List Operand) :
    SymWhyV2 :=
  match symWhyOperandsV2 localsT mem slotsT args with
  | (_, some why) => why
  -- Unreachable when `symEvalOperandsWithTreesV2` failed, since both read
  -- the same operands with the same evaluator.
  | (_, none) => .termKind

/-- The operands an rvalue reads, in the order `symEvalRvalueWithTreesV2`
reads them. Rvalues that read a place rather than an operand list none. -/
@[expose] def rvalueOperandsV2 : Rvalue → List Operand
  | .use op | .useRetag op | .unaryOp _ op | .cast _ op _ => [op]
  | .binaryOp _ l r => [l, r]
  | .aggregateTuple ops | .aggregateStruct _ ops | .aggregateArray _ ops => ops
  | .aggregateRange _ a b => [a, b]
  | .repeat_ _ _ _ | .ref _ _ | .addressOf _ _ | .fakeAddressOf _
  | .discriminant _ | .aggregateRangeTo _ _ | .aggregateRangeFrom _ _
  | .aggregateOption _ _ _ | .aggregateAdtEnum _ _ _ | .aggregateUnion _ _ _
  | .aggregateRawPtr _ _ _ _ | .reifyFnPtr _ _ _ | .aggregateOrdering _
  | .unsupported => []

/-- The place an rvalue reads through a reference, raw pointer, or
discriminant, if any. -/
@[expose] def rvaluePlaceV2? : Rvalue → Option Place
  | .ref _ p | .addressOf _ p | .fakeAddressOf p | .discriminant p => some p
  | .use _ | .useRetag _ | .unaryOp _ _ | .cast _ _ _ | .binaryOp _ _ _
  | .aggregateTuple _ | .aggregateStruct _ _ | .aggregateArray _ _
  | .aggregateRange _ _ _ | .repeat_ _ _ _ | .aggregateRangeTo _ _
  | .aggregateRangeFrom _ _ | .aggregateOption _ _ _ | .aggregateAdtEnum _ _ _
  | .aggregateUnion _ _ _ | .aggregateRawPtr _ _ _ _ | .reifyFnPtr _ _ _
  | .aggregateOrdering _ | .unsupported => none

/-- Why `symEvalRvalueWithTreesV2` returned `none` for `rv` with destination
type `dstTy`: the first operand or place that cannot be read, or else the
rvalue itself at the types of its operands. -/
@[expose] noncomputable def symWhyRvalueV2 (localsT : BinTree MirTy)
    (slotsT : BinTree SymSlotV2) (mem : SymMemV2) (dstTy : MirTy)
    (rv : Rvalue) : SymWhyV2 :=
  match rvaluePlaceV2? rv with
  | some p =>
    -- `symWhyLocalV2`'s cases, except that a readable local of any type
    -- reports the rvalue: the rvalue, not the local, is then unsupported.
    -- Listing every slot avoids a wildcard match on `SymOperandWhyV2`.
    match binTreeGet? localsT p.localId with
    | none => .place p (.unknownLocal p.localId)
    | some ty =>
      match binTreeGet? slotsT p.localId with
      | none => .place p (.unknownLocal p.localId)
      | some .dead => .place p (.localDead p.localId)
      | some (.uninit _) => .place p (.localUninit p.localId)
      | some (.partialTuple _) => .place p (.localPartiallyMoved p.localId)
      | some (.val _) => .rvalue rv [ty] dstTy
  | none =>
    match symWhyOperandsV2 localsT mem slotsT (rvalueOperandsV2 rv) with
    | (_, some why) => why
    | (tys, none) => .rvalue rv tys dstTy

/-- A `Prop` with no proofs, indexed by the error it reports. A goal
`SymExecFailedV2 e` cannot be closed; it exists only to display `e`. -/
inductive SymExecFailedV2 : SymErrV2 → Prop

/-- `SymExecOkV2 r` holds exactly when symbolic execution produced a tree
(`SymExecOkV2.exists_ok`). Its argument after `intro` is the outcome: for a
tree the goal is `True`, and for a failure with `e` it is the unprovable
`SymExecFailedV2 e`. So

```lean
example :
    SymExecOkV2 (symExecTreeV2 body cuts fuel (initSymFrameV2 0 body) []) := by
  intro _
  dsimp
```

succeeds when execution does, and otherwise leaves `⊢ SymExecFailedV2 e` with
the reason `e` reduced, where a failed `rfl` against the expected tree would
only print the unreduced call. `intro` evaluates the executor far enough to
expose the binder; `dsimp` then reduces the reason (`dsimp only` is not
enough: the reason can depend on local-map lookups and slot tests that only
the default simp set reduces). -/
@[expose] def SymExecOkV2 : Except SymErrV2 SymTreeV2 → Prop
  | .ok _ => Unit → True
  | .error e => Unit → SymExecFailedV2 e

/-- A proof of `SymExecOkV2 r` yields the tree. -/
theorem SymExecOkV2.exists_ok {r : Except SymErrV2 SymTreeV2}
    (h : SymExecOkV2 r) : ∃ t, r = .ok t := by
  cases r with
  | error e => exact nomatch h ()
  | ok t => exact ⟨t, rfl⟩

end Anneal.MirSymExec.V2

end
