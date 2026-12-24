-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirSymExec.V2.Program.Statements

public section

/-!
# Branches, direct calls and returns

Use the same callee identity and continuation as MIR. The caller stays
at the call until the matching return writes the result. Every proposed
push and pop carries the corresponding evaluator equation. In particular,
an invalid argument, a dead destination or an invalid return cannot be
treated as a successful call.
-/

namespace Anneal.MirSymExec.V2.ProgramExec

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp

@[expose] noncomputable def jumpBool (f : FrameState) (m : MemoryState)
    (cm : CallerMemory) (tgts : SwitchTargets) (test : Bool) :
    Plan Transition :=
  match evalBoolSwitchBranches test tgts.otherwise tgts.branches with
  | .error _ => .stuck
  | .ok tgt => .leaf (jumpToBlock f m cm tgt)

@[expose] noncomputable def switchBool (b : Body) (f : FrameState)
    (m : MemoryState) (cm : CallerMemory) (op : Operand)
    (tgts : SwitchTargets) : Plan Transition :=
  match evalPrimitiveOperandV2 b.locals f.locals m op with
  | .ok (.bool test, ls, m₁) =>
    let jump := jumpBool { f with locals := ls } m₁ cm tgts
    .branch test (jump true) (jump false)
  | _ => .stuck

theorem switchBool_sound (p : Program) (b : Body) (bb : BasicBlock)
    (f : FrameState) (m : MemoryState) (cm : CallerMemory)
    (op : Operand) (tgts : SwitchTargets)
    (h : bb.terminator = .switchInt op tgts) :
    (switchBool b f m cm op tgts).Represents
      (evalTerminatorV2 b bb f m cm p.panicStrategy p.hasLocalPanicHandler
        p.overflowChecks) := by
  unfold switchBool
  cases ev : evalPrimitiveOperandV2 b.locals f.locals m op with
  | error _ => exact Plan.represents_stuck _
  | ok res =>
    let ⟨v, ls, m₁⟩ := res
    cases v with
    | bool test =>
      intro post ht
      dsimp only [evalTerminatorV2]
      rw [h]
      dsimp only
      rw [ev]
      dsimp only
      cases test <;>
        cases eq : evalBoolSwitchBranches _ tgts.otherwise tgts.branches <;>
        first
          | exact ht
          | simp only [Plan.Holds, jumpBool, eq, ite_bool_false rfl] at ht <;> first
            | exact ht
            | exact False.elim ht
    | _ => exact Plan.represents_stuck _

@[expose] noncomputable def assertion (p : Program) (b : Body)
    (f : FrameState) (m : MemoryState) (cm : CallerMemory)
    (op : Operand) (expected : Bool) (msg : AssertKind)
    (target : BasicBlockId) (unwind : UnwindAction) : Plan Transition :=
  match evalPrimitiveOperandV2 b.locals f.locals m op with
  | .ok (.bool test, ls, m₁) =>
    let f₁ := { f with locals := ls }
    .branch (test == expected)
      (.leaf (jumpToBlock f₁ m₁ cm target))
      (if assertMsgMayPanicV2 msg p.overflowChecks then
        .leaf (evalSingleFrameUnwindPanicV2 b f₁ m₁ cm p.panicStrategy
          unwind p.hasLocalPanicHandler)
       else .stuck)
  | _ => .stuck

theorem assertion_sound (p : Program) (b : Body) (bb : BasicBlock)
    (f : FrameState) (m : MemoryState) (cm : CallerMemory)
    (op : Operand) (expected : Bool) (msg : AssertKind)
    (target : BasicBlockId) (unwind : UnwindAction)
    (h : bb.terminator = .assert op expected msg target unwind) :
    (assertion p b f m cm op expected msg target unwind).Represents
      (evalTerminatorV2 b bb f m cm p.panicStrategy p.hasLocalPanicHandler
        p.overflowChecks) := by
  unfold assertion
  cases ev : evalPrimitiveOperandV2 b.locals f.locals m op with
  | error _ => exact Plan.represents_stuck _
  | ok res =>
    let ⟨v, ls, m₁⟩ := res
    cases v with
    | bool test =>
      intro post ht
      dsimp only [evalTerminatorV2]
      rw [h]
      dsimp only
      rw [ev]
      dsimp only [Plan.Holds] at ht
      dsimp only
      cases he : (test == expected) with
      | true => rw [he] at ht; exact ht
      | false =>
        rw [he] at ht
        cases hp : assertMsgMayPanicV2 msg p.overflowChecks with
        | false => rw [hp] at ht; exact False.elim ht
        | true => rw [hp] at ht; exact ht
    | _ => exact Plan.represents_stuck _

/-- Instantiate each callee's entry frame with the actual argument values.
The returned state includes the effect of argument moves in the caller. -/
@[expose] noncomputable def push (p : Program) (b : Body) (f : FrameState)
    (cs : List FrameState) (m : MemoryState) (cm : CallerMemory)
    (id : DefId) (args : List Operand) (dst : Place) (t : BasicBlockId)
    (uw : UnwindAction) : Plan Transition :=
  match Trusted.MirSemantics.getElem? p.bodies id with
  | none => .stuck
  | some callee =>
    match evalArgOperandsV2 b.locals f.locals m args with
    | .error _ => .stuck
    | .ok (vs, ls, m₁) =>
      let inner : FrameState := {
        defId := id
        blockIdx := 0
        stmtIdx := 0
        locals := initLocalsLoop callee (argValues vs) 0 callee.locals
        retDst? := some dst
        retTarget? := some t
      }
      .predict (evalCallV2 p b f cs m cm id args dst (some t) uw)
        (.step (stackStateV2 (inner :: { f with locals := ls } :: cs) cm m₁))

theorem push_sound (p : Program) (b : Body) (f : FrameState)
    (cs : List FrameState) (m : MemoryState) (cm : CallerMemory)
    (id : DefId) (args : List Operand) (dst : Place) (t : BasicBlockId)
    (uw : UnwindAction) :
    (push p b f cs m cm id args dst t uw).Represents
      (evalCallV2 p b f cs m cm id args dst (some t) uw) := by
  unfold push
  cases Trusted.MirSemantics.getElem? p.bodies id with
  | none => exact Plan.represents_stuck _
  | some callee =>
    dsimp only
    cases evalArgOperandsV2 b.locals f.locals m args with
    | error _ => exact Plan.represents_stuck _
    | ok r => exact Plan.represents_predict _ _

/-- Pop a direct call returning an immediate value. The memory argument to
the resumed frame must account for all deallocations on return. -/
@[expose] noncomputable def pop (p : Program) (b : Body) (bb : BasicBlock)
    (f c : FrameState) (cs : List FrameState) (m : MemoryState)
    (cm : CallerMemory) (after : MemoryState) : Plan Transition :=
  match f.retDst?, f.retTarget?, Trusted.MirSemantics.getElem? f.locals 0 with
  | some dst, some t, some (.immediate (some v)) =>
    match Trusted.MirSemantics.setElem? c.locals dst.localId
        (.immediate (some v)) with
    | none => .stuck
    | some ls =>
      .predict (evalReturnToCallerV2 p b bb f c cs m cm)
        (.step (stackStateV2
          ({ c with blockIdx := t, stmtIdx := 0, locals := ls } :: cs)
          cm after))
  | _, _, _ => .stuck

theorem pop_sound (p : Program) (b : Body) (bb : BasicBlock)
    (f c : FrameState) (cs : List FrameState) (m : MemoryState)
    (cm : CallerMemory) (after : MemoryState) :
    (pop p b bb f c cs m cm after).Represents
      (evalReturnToCallerV2 p b bb f c cs m cm) := by
  unfold pop
  cases f.retDst? with
  | none => exact Plan.represents_stuck _
  | some dst =>
    cases f.retTarget? with
    | none => exact Plan.represents_stuck _
    | some _ =>
      cases Trusted.MirSemantics.getElem? f.locals 0 with
      | none => exact Plan.represents_stuck _
      | some s =>
        cases s with
        | immediate opt =>
          cases opt with
          | none => exact Plan.represents_stuck _
          | some v =>
            dsimp only
            cases Trusted.MirSemantics.setElem? c.locals dst.localId
                (.immediate (some v)) with
            | none => exact Plan.represents_stuck _
            | some _ => exact Plan.represents_predict _ _
        | _ => exact Plan.represents_stuck _

/-- A wrapping integer method is a checked MIR sysroot call. Reuse the
arithmetic expressions and the immediate write rule from assignments. -/
@[expose] noncomputable def sysroot (p : Program) (b : Body) (f : FrameState)
    (m : MemoryState) (cm : CallerMemory) (op : SysrootNumOp)
    (args : List Operand) (id : LocalId) (t : BasicBlockId)
    (uw : UnwindAction) : Plan Transition :=
  if !sysrootCallTargetAdmittedV2 b (sysrootNumBody op) args ⟨id, []⟩
      (some t) uw p.panicStrategy then
    .stuck
  else
    match evalArgOperandsV2 b.locals f.locals m args with
    | .ok ([(_, a), (_, c)], ls, m₁) =>
      let bop := sysrootNumBinOp op.kind
      match binaryValue bop a c with
      | none => .stuck
      | some v =>
        .require (evalBinOp bop a c = .ok v)
          ((write ls m₁ id (.int op.width op.signed) v).bind (fun r =>
            match r with
            | .error _ => .stuck
            | .ok (ls', m₂) =>
              .leaf (jumpToBlock { f with locals := ls' } m₂ cm t)))
    | _ => .stuck

theorem sysroot_sound (p : Program) (b : Body) (bb : BasicBlock)
    (f : FrameState) (m : MemoryState) (cm : CallerMemory)
    (op : SysrootNumOp) (args : List Operand) (id : LocalId)
    (t : BasicBlockId) (uw : UnwindAction)
    (h : bb.terminator = .sysrootCall op args ⟨id, []⟩ (some t) uw) :
    (sysroot p b f m cm op args id t uw).Represents
      (evalTerminatorV2 b bb f m cm p.panicStrategy
        p.hasLocalPanicHandler p.overflowChecks) := by
  unfold sysroot
  cases ha : sysrootCallTargetAdmittedV2 b (sysrootNumBody op) args ⟨id, []⟩
      (some t) uw p.panicStrategy with
  | false => exact Plan.represents_stuck _
  | true =>
    rw [ite_bool_false (b := !true) rfl]
    cases he : evalArgOperandsV2 b.locals f.locals m args with
    | error _ => exact Plan.represents_stuck _
    | ok r =>
      let ⟨vs, ls, m₁⟩ := r
      cases vs with
      | nil => exact Plan.represents_stuck _
      | cons a vs =>
        cases vs with
        | nil => exact Plan.represents_stuck _
        | cons c vs =>
          cases vs with
          | cons _ _ => exact Plan.represents_stuck _
          | nil =>
            dsimp only
            cases binaryValue (sysrootNumBinOp op.kind) a.2 c.2 with
            | none => exact Plan.represents_stuck _
            | some v =>
              apply Plan.represents_require
              intro hop
              apply Plan.represents_bind
                (write_sound ls m₁ id (.int op.width op.signed) v)
              cases hw : writePlaceDestV2 ls m₁ (.local id)
                  (.int op.width op.signed) v with
              | error _ => exact Plan.represents_stuck _
              | ok r =>
                let ⟨ls', m₂⟩ := r
                have hw' : writePlaceV2 b.locals ls m₁ ⟨id, []⟩
                    (.int op.width op.signed) v = .ok (ls', m₂) := hw
                simp only [evalTerminatorV2, h, ha, ite_bool_false (b := !true)
                  rfl, he, hop, hw']
                exact Plan.represents_leaf _

end Anneal.MirSymExec.V2.ProgramExec
