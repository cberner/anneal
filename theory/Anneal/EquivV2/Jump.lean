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
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.AutoV2.Lists
public import Anneal.AutoV2.Step
public import Anneal.EquivV2.Silent

public section

/-!
# Steps within a body that do not fault (`Anneal.EquivV2.Jump`)

These lemmas say what a statement, a jump, or a branch did, given that it did
not fault.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- The step from `s` neither has undefined behavior nor is unsupported. -/
@[expose] def NoFault (p : Program) (s : State) : Prop :=
  ∀ k, evalStepV2 p s ≠ .fault k

/-- The active frame is about to run the statements `rest` of block `bb`, and
then its terminator. -/
structure At (p : Program) (frame : FrameState) (body : Body) (bb : BasicBlock)
    (rest : List StatementKind) : Prop where
  code : activeFrameBody p frame = some body
  block : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
    some bb
  rest : bb.statements.drop frame.stmtIdx = rest
  le : frame.stmtIdx ≤ bb.statements.length

theorem drop_cons {α : Type} : ∀ {xs : List α} {n : Nat} {y : α} {ys : List α},
    xs.drop n = y :: ys → Trusted.MirSemantics.getElem? xs n = some y ∧
      xs.drop (n + 1) = ys ∧ n + 1 ≤ xs.length
  | [], 0, _, _, h | [], _ + 1, _, _, h => by injection h
  | x :: xs, 0, _, _, h => by
    injection h with h1 h2
    subst h1
    subst h2
    exact ⟨rfl, rfl, Nat.succ_le_succ (Nat.zero_le _)⟩
  | x :: xs, n + 1, _, _, h => by
    exact match drop_cons (xs := xs) h with
    | ⟨h1, h2, h3⟩ => ⟨h1, h2, Nat.succ_le_succ h3⟩

theorem drop_nil {α : Type} : ∀ {xs : List α} {n : Nat}, xs.drop n = [] →
    n ≤ xs.length → n = xs.length
  | [], 0, _, _ => rfl
  | [], _ + 1, _, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: _, 0, h, _ => by injection h
  | _ :: xs, n + 1, h, hl =>
    congrArg Nat.succ (drop_nil (xs := xs) h (Nat.le_of_succ_le_succ hl))

/-- Reading at the length of a list fails. -/
theorem getElem?_length {α : Type} :
    ∀ xs : List α, Trusted.MirSemantics.getElem? xs xs.length = none
  | [] => rfl
  | _ :: xs => getElem?_length xs

/-- Statements that the comparison supports. -/
@[expose] def isPlain : StatementKind → Bool
  | .nop | .storageLive _ | .storageDead _ | .assign _ _ | .placeMention _ =>
    true
  | _ => false

section
variable {p : Program} {frame : FrameState} {callers : List FrameState}
  {body : Body} {bb : BasicBlock} {m : MemoryState} {cm : CallerMemory}

/-- After all statements, the frame is at the terminator. -/
theorem At.term (h : At p frame body bb []) :
    AutoV2.AtTerm p frame body bb := by
  have hn := drop_nil h.rest h.le
  refine ⟨h.code, h.block, ?_, ?_⟩
  · rw [hn]; exact getElem?_length _
  · rw [hn]; exact nat_beq_refl _

/-- The step of a statement. -/
theorem stmt_step {stmt : StatementKind} {rest : List StatementKind}
    (h : At p frame body bb (stmt :: rest)) :
    evalStepV2 p ⟨frame :: callers, cm, m⟩ =
      attachCallers callers (evalStatementV2 body frame m cm stmt) := by
  unfold evalStepV2
  dsimp only
  rw [h.code]
  dsimp only
  rw [h.block]
  dsimp only
  rw [(drop_cons h.rest).1]

/-- A statement does not end an execution. -/
theorem stmt_not_done {stmt : StatementKind} (hs : isPlain stmt = true)
    (o : TerminalOut) : evalStatementV2 body frame m cm stmt ≠ .done o := by
  intro he
  unfold evalStatementV2 at he
  cases stmt with
  | nop => injection he
  | storageLive k =>
    dsimp only at he
    cases h1 : Trusted.MirSemantics.getElem? body.locals k with
    | none => rw [h1] at he; injection he
    | some t =>
      cases h2 : Trusted.MirSemantics.getElem? frame.locals k with
      | none => rw [h1, h2] at he; injection he
      | some s =>
        rw [h1, h2] at he
        dsimp only at he
        cases h3 : Trusted.MirSemantics.setElem? frame.locals k
            (liveUninitSlot t) with
        | none => rw [h3] at he; injection he
        | some l =>
          rw [h3] at he
          dsimp only at he
          cases h4 : deallocateLocal m s with
          | error k => rw [h4] at he; injection he
          | ok m1 => rw [h4] at he; injection he
  | storageDead k =>
    dsimp only at he
    cases h0 : Nat.beq k 0 with
    | true => rw [h0] at he; injection he
    | false =>
      rw [h0] at he
      cases h2 : Trusted.MirSemantics.getElem? frame.locals k with
      | none => rw [h2] at he; injection he
      | some s =>
        rw [h2] at he
        dsimp only at he
        cases h3 : Trusted.MirSemantics.setElem? frame.locals k .dead with
        | none => rw [h3] at he; injection he
        | some l =>
          rw [h3] at he
          dsimp only at he
          cases h4 : deallocateLocal m s with
          | error k => rw [h4] at he; injection he
          | ok m1 => rw [h4] at he; injection he
  | assign dst rv =>
    dsimp only at he
    cases h1 : placeStaticTyV2 body.locals dst with
    | none => rw [h1] at he; injection he
    | some d =>
      rw [h1] at he
      dsimp only at he
      cases h2 : resolvePlaceDestV2 body.locals frame.locals m dst d with
      | error k => rw [h2] at he; injection he
      | ok dest =>
        rw [h2] at he
        dsimp only at he
        cases h3 : evalRvalueV2 body.locals frame.locals m d rv body.vtables with
        | error k => rw [h3] at he; injection he
        | ok q =>
          exact match q, h3 with
          | (v, ls1, m1), h3 => by
            rw [h3] at he
            dsimp only at he
            cases h4 : writePlaceDestV2 ls1 m1 dest d v with
            | error k => rw [h4] at he; injection he
            | ok q =>
              exact match q, h4 with
              | (ls2, m2), h4 => by
                rw [h4] at he
                dsimp only at he
                cases h5 : checkAssignCopyHazardV2 body.locals frame.locals m
                    dest d rv with
                | error k => rw [h5] at he; injection he
                | ok u => rw [h5] at he; injection he
  | placeMention pl =>
    dsimp only at he
    cases h1 : readPlaceV2 body.locals frame.locals m false pl with
    | error k => rw [h1] at he; injection he
    | ok q =>
      exact match q, h1 with
      | (t, _, _, _), h1 => by
        rw [h1] at he
        dsimp only at he
        cases h2 : placeMentionZstDerefV2 pl t with
        | true => rw [h2] at he; injection he
        | false => rw [h2] at he; injection he
  | _ => injection hs

/-- What a statement that does not fault did. -/
theorem stmt_inv {stmt : StatementKind} {rest : List StatementKind}
    (h : At p frame body bb (stmt :: rest)) (hs : isPlain stmt = true)
    (hN : NoFault p ⟨frame :: callers, cm, m⟩) :
    ∃ s', evalStatementV2 body frame m cm stmt = .step s' ∧
      evalStepV2 p ⟨frame :: callers, cm, m⟩ =
        .step { s' with frames := s'.frames ++ callers } := by
  have hE := stmt_step (callers := callers) (m := m) (cm := cm) h
  cases hR : evalStatementV2 body frame m cm stmt with
  | done o => exact absurd hR (stmt_not_done hs o)
  | fault k =>
    rw [hR] at hE
    refine absurd ?_ (hN k)
    rw [hE]
    cases callers <;> rfl
  | step s' =>
    exact ⟨s', rfl, AutoV2.step_stmt h.code h.block (drop_cons h.rest).1 hR⟩

/-- The next position after a statement. -/
theorem At.next {stmt : StatementKind} {rest : List StatementKind}
    (h : At p frame body bb (stmt :: rest)) (ls : List LocalSlot) :
    At p { frame with stmtIdx := frame.stmtIdx + 1, locals := ls } body bb
      rest := by
  have hd := drop_cons h.rest
  exact ⟨h.code, h.block, hd.2.1, hd.2.2⟩

/-- The target of a branch on `v`. -/
@[expose] noncomputable def branchTo (v : Val) (targets : SwitchTargets) :
    Except FaultKind BasicBlockId :=
  match v with
  | .scalar sv =>
    evalSwitchBranches sv.width sv.bits targets.otherwise targets.branches
  | .bool b => evalBoolSwitchBranches b targets.otherwise targets.branches
  | _ => .error .unsupported

theorem switch_error {discr : Operand} {targets : SwitchTargets} {k : FaultKind}
    (h : AutoV2.AtTerm p frame body bb)
    (ht : bb.terminator = .switchInt discr targets)
    (hv : evalPrimitiveOperandV2 body.locals frame.locals m discr = .error k) :
    evalStepV2 p ⟨frame :: callers, cm, m⟩ = .fault k := by
  unfold evalStepV2
  dsimp only
  rw [h.code]
  dsimp only
  rw [h.block]
  dsimp only
  rw [h.done, h.idx, ht]
  change attachCallers callers (evalTerminatorV2 body bb frame m cm _ _ _) = _
  unfold evalTerminatorV2
  rw [ht]
  dsimp only
  rw [hv]
  cases callers <;> rfl

theorem switch_noTarget {discr : Operand} {targets : SwitchTargets}
    {k : FaultKind} {v : Val} {ls1 : List LocalSlot} {m1 : MemoryState}
    (h : AutoV2.AtTerm p frame body bb)
    (ht : bb.terminator = .switchInt discr targets)
    (hv : evalPrimitiveOperandV2 body.locals frame.locals m discr =
      .ok (v, ls1, m1)) (hK : (∃ sv, v = .scalar sv) ∨ ∃ b, v = .bool b)
    (hT : branchTo v targets = .error k) :
    evalStepV2 p ⟨frame :: callers, cm, m⟩ = .fault k := by
  unfold evalStepV2
  dsimp only
  rw [h.code]
  dsimp only
  rw [h.block]
  dsimp only
  rw [h.done, h.idx, ht]
  change attachCallers callers (evalTerminatorV2 body bb frame m cm _ _ _) = _
  unfold evalTerminatorV2
  rw [ht]
  dsimp only
  rw [hv]
  unfold branchTo at hT
  exact match hK with
  | .inl ⟨sv, h1⟩ => by
    subst h1
    dsimp only at hT
    dsimp only
    rw [hT]
    cases callers <;> rfl
  | .inr ⟨b, h1⟩ => by
    subst h1
    dsimp only at hT
    dsimp only
    rw [hT]
    cases callers <;> rfl

/-- What a branch that does not fault did. -/
theorem switch_inv {discr : Operand} {targets : SwitchTargets}
    (h : AutoV2.AtTerm p frame body bb)
    (ht : bb.terminator = .switchInt discr targets)
    (hN : NoFault p ⟨frame :: callers, cm, m⟩)
    (hK : ∀ {v : Val} {ls1 : List LocalSlot} {m1 : MemoryState},
      evalPrimitiveOperandV2 body.locals frame.locals m discr =
        .ok (v, ls1, m1) → (∃ sv, v = .scalar sv) ∨ ∃ b, v = .bool b) :
    ∃ v ls1 m1 t, evalPrimitiveOperandV2 body.locals frame.locals m discr =
        .ok (v, ls1, m1) ∧ branchTo v targets = .ok t ∧
      evalStepV2 p ⟨frame :: callers, cm, m⟩ =
        .step (AutoV2.jumpState frame callers ls1 m1 cm t) := by
  cases hv : evalPrimitiveOperandV2 body.locals frame.locals m discr with
  | error k => exact absurd (switch_error h ht hv) (hN k)
  | ok q =>
    exact match q, hv with
    | (v, ls1, m1), hv => by
      have hKv := hK hv
      cases hT : branchTo v targets with
      | error k => exact absurd (switch_noTarget h ht hv hKv hT) (hN k)
      | ok t =>
        refine ⟨v, ls1, m1, t, rfl, hT, AutoV2.step_switch h ht hv ?_⟩
        exact match hKv with
        | .inl ⟨sv, h1⟩ => by subst h1; exact hT
        | .inr ⟨b, h1⟩ => by subst h1; exact hT

/-- A terminator that faults in both copies of the semantics faults. -/
theorem term_fault {uw : UnwindAction} {k : FaultKind}
    (h : AutoV2.AtTerm p frame body bb)
    (ht : AutoV2.panicEdge bb.terminator = some uw)
    (hOne : evalTerminatorV2 body bb frame m cm p.panicStrategy
      p.hasLocalPanicHandler p.overflowChecks = .fault k)
    (hMulti : p.panicStrategy = .unwind →
      evalUnwindableTermWithCallersV2 p body bb frame callers m cm =
        .fault k) :
    evalStepV2 p ⟨frame :: callers, cm, m⟩ = .fault k :=
  AutoV2.step_out (o := .fault k) h ht hOne hMulti
    (fun _ _ _ hc => by injection hc)

/-- What an assertion that does not fault did. -/
theorem assert_inv {cond : Operand} {expected : Bool} {msg : AssertKind}
    {t : BasicBlockId} {uw : UnwindAction} (h : AutoV2.AtTerm p frame body bb)
    (ht : bb.terminator = .assert cond expected msg t uw)
    (hN : NoFault p ⟨frame :: callers, cm, m⟩) :
    ∃ b ls1 m1, evalPrimitiveOperandV2 body.locals frame.locals m cond =
        .ok (.bool b, ls1, m1) ∧
      ((b = expected ∧ evalStepV2 p ⟨frame :: callers, cm, m⟩ =
          .step (AutoV2.jumpState frame callers ls1 m1 cm t)) ∨
        (b = !expected ∧ evalStepV2 p ⟨frame :: callers, cm, m⟩ =
          AutoV2.afterPanic p body { frame with locals := ls1 } callers m1 cm
            uw)) := by
  have hEdge : AutoV2.panicEdge bb.terminator = some uw := by rw [ht]; rfl
  cases hv : evalPrimitiveOperandV2 body.locals frame.locals m cond with
  | error k =>
    refine absurd (term_fault h hEdge ?_ fun hps => ?_) (hN k)
    · unfold evalTerminatorV2; rw [ht]; dsimp only; rw [hv]
    · unfold evalUnwindableTermWithCallersV2
      rw [hps, ht]; dsimp only; rw [hv]
  | ok q =>
    exact match q, hv with
    | (v, ls1, m1), hv => by
      cases v with
      | bool b =>
        have hS := AutoV2.step_assert (callers := callers) (cm := cm) h ht hv
        cases hb : b == expected with
        | true =>
          rw [hb] at hS
          refine ⟨b, ls1, m1, rfl, .inl ⟨?_, hS⟩⟩
          cases b <;> cases expected <;> first | rfl | injection hb
        | false =>
          rw [hb] at hS
          cases hM : assertMsgMayPanicV2 msg p.overflowChecks with
          | false => rw [hM] at hS; exact absurd hS (hN _)
          | true =>
            rw [hM] at hS
            refine ⟨b, ls1, m1, rfl, .inr ⟨?_, hS⟩⟩
            cases b <;> cases expected <;> first | rfl | injection hb
      | _ =>
        refine absurd (term_fault h hEdge ?_ fun hps => ?_) (hN .unsupported)
        · unfold evalTerminatorV2; rw [ht]; dsimp only; rw [hv]
        · unfold evalUnwindableTermWithCallersV2
          rw [hps, ht]; dsimp only; rw [hv]

end

end Anneal.EquivV2
