-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirSymExec.V2.Program.Core

public section

/-!
# Executing a captured program

The bounded interpreter works over the entire state, including the caller
stack. Instructions that reduce without specialization use `evalStepV2`
directly. A fault blocks the proof. At a fuel limit `segment` requires a
proof for the remaining execution, while `run` rejects unfinished paths.
-/

namespace Anneal.MirSymExec.V2.ProgramExec

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp

/-- Guess that a shared read returns the value seen at promotion. A second
borrow may reuse the same indirect slot. If the hint is stale, the actual
read must still validate the entire result before we can continue. -/
@[expose] noncomputable def copyValue (actual : RvResult)
    (ls : List LocalSlot) (m : MemoryState) (proj : List ProjectionElem)
    (last : Option Val) : Plan RvResult :=
  match proj, last with
  | [.deref], some v => .predict actual (.ok (v, ls, m))
  | _, _ => .leaf actual

theorem copyValue_sound (actual : RvResult) (ls : List LocalSlot)
    (m : MemoryState) (proj : List ProjectionElem) (last : Option Val) :
    (copyValue actual ls m proj last).Represents actual := by
  cases proj with
  | nil => exact Plan.represents_leaf _
  | cons p tail =>
    cases tail with
    | cons _ _ => cases p <;> exact Plan.represents_leaf _
    | nil =>
      cases last <;> cases p <;> first
        | exact Plan.represents_leaf _
        | exact Plan.represents_predict _ _

/-- Evaluating the fields determines the value and the effects of moving
them. Keep the validity check on symbolic fields as a proof obligation. -/
@[expose] noncomputable def buildStruct (b : Body) (f : FrameState)
    (m : MemoryState) (ty : MirTy) (l : StructLayout) (ts : List MirTy)
    (fields : List Operand) : Plan RvResult :=
  if !MirTy.beq ty (.struct_ l ts) then .stuck else
  match evalArgOperandsV2 b.locals f.locals m fields with
  | .error _ => .stuck
  | .ok (vs, ls, mem) =>
    if !typedArgsMatchV2 vs ts then .stuck else
    .require (checkValV2List (argValues vs) ts = true)
      (.leaf (.ok (.tuple (argValues vs), ls, mem)))

theorem buildStruct_sound (b : Body) (f : FrameState)
    (m : MemoryState) (ty : MirTy) (l : StructLayout) (ts : List MirTy)
    (fields : List Operand) :
    (buildStruct b f m ty l ts fields).Represents
      (evalRvalueV2 b.locals f.locals m ty
        (.aggregateStruct (.struct_ l ts) fields) b.vtables) := by
  unfold buildStruct
  cases ht : MirTy.beq ty (.struct_ l ts) with
  | false => exact Plan.represents_stuck _
  | true =>
    rw [ite_bool_false (b := !true) rfl]
    cases he : evalArgOperandsV2 b.locals f.locals m fields with
    | error _ => exact Plan.represents_stuck _
    | ok r =>
      let ⟨vs, ls, mem⟩ := r
      dsimp only
      cases ha : typedArgsMatchV2 vs ts with
      | false => exact Plan.represents_stuck _
      | true =>
        apply Plan.represents_require
        intro hc
        simp only [evalRvalueV2, ht, he, ha, hc]
        exact Plan.represents_leaf _

@[expose] noncomputable def rhs (b : Body) (f : FrameState)
    (m : MemoryState) (last : Option Val) (rv : Rvalue) (ty : MirTy) : Plan RvResult :=
  match rv with
  | .ref .shared ⟨id, []⟩ => borrow b.locals f.locals m ty id
  | .use (.copy p) =>
    copyValue (evalRvalueV2 b.locals f.locals m ty rv b.vtables)
      f.locals m p.projection last
  | .binaryOp op a c => binary b.locals f.locals m op a c
  | .aggregateStruct (.struct_ l ts) fields => buildStruct b f m ty l ts fields
  | _ => .leaf (evalRvalueV2 b.locals f.locals m ty rv b.vtables)

theorem rhs_sound (b : Body) (f : FrameState)
    (m : MemoryState) (last : Option Val) (rv : Rvalue) (ty : MirTy) :
    (rhs b f m last rv ty).Represents
      (evalRvalueV2 b.locals f.locals m ty rv b.vtables) := by
  cases rv with
  | ref permission place =>
    cases permission with
    | «mut» => exact Plan.represents_leaf _
    | shared =>
      cases place with
      | mk id proj =>
        cases proj with
        | nil => exact borrow_sound _ _ _ _ _
        | cons _ _ => exact Plan.represents_leaf _
  | use op =>
    cases op with
    | copy p => exact copyValue_sound _ _ _ _ _
    | _ => exact Plan.represents_leaf _
  | binaryOp _ _ _ => exact binary_sound _ _ _ _ _ _ _ _
  | aggregateStruct st fields =>
    cases st with
    | struct_ l ts => exact buildStruct_sound _ _ _ _ _ _ _
    | _ => exact Plan.represents_leaf _
  | _ => exact Plan.represents_leaf _

/-- A symbolic caller tail should not force a case split on whether
this is the outermost frame. Inspect the transition first. -/
@[expose] def attach (cs : List FrameState) : Transition → Transition
  | .step s => .step { s with frames := s.frames ++ cs }
  | r => r

theorem attach_eq (cs : List FrameState) (r : Transition) :
    attach cs r = attachCallers cs r := by
  cases cs with
  | nil =>
    cases r with
    | step s => dsimp only [attach]; rw [List.append_nil]; rfl
    | _ => rfl
  | cons _ _ => cases r <;> rfl

@[expose] noncomputable def resume (cs : List FrameState)
    (plan : Plan Transition) : Plan Transition :=
  plan.bind (fun r => .leaf (attach cs r))

theorem resume_sound (cs : List FrameState)
    {plan : Plan Transition} {r : Transition} (h : plan.Represents r) :
    (resume cs plan).Represents (attachCallers cs r) := by
  apply Plan.represents_bind h
  rw [attach_eq]
  exact Plan.represents_leaf _

/-- Keep a deallocation symbolic instead of searching through the caller's
unknown allocations. The fallback cannot validate a transition. Both
`storageDead` and `pop` require success with exactly the proposed memory. -/
@[expose] def afterFree (m : MemoryState) (res : Except FaultKind MemoryState) :
    MemoryState :=
  match res with
  | .ok mem => mem
  | .error _ => m

theorem afterFree_eq {res : Except FaultKind MemoryState} {m m' : MemoryState}
    (h : res = .ok m') : afterFree m res = m' := by
  rw [h]
  rfl

theorem afterFree_ok {res : Except FaultKind MemoryState} {m m' : MemoryState}
    (h : res = .ok m') : res = .ok (afterFree m res) := by
  rw [afterFree_eq h, h]

@[expose] noncomputable def released (m : MemoryState) (mp : MemPlace) :
    MemoryState := afterFree m (deallocateStack m mp)

/-- A spilled temporary can go out of scope before the enclosing frame.
Keep its dead allocation in the history, including its original bytes. -/
@[expose] noncomputable def storageDead (b : Body) (f : FrameState)
    (m : MemoryState) (cm : CallerMemory) (id : LocalId) : Plan Transition :=
  match Trusted.MirSemantics.getElem? f.locals id with
  | some (.indirect mp) =>
    if Nat.beq id 0 then .stuck
    else
      match Trusted.MirSemantics.setElem? f.locals id .dead with
      | none => .stuck
      | some ls =>
        let next := released m mp
        .require (deallocateStack m mp = .ok next)
          (.leaf (.step (stateV2
            { f with stmtIdx := f.stmtIdx + 1, locals := ls } cm next)))
  | _ => .leaf (evalStatementV2 b f m cm (.storageDead id))

theorem storageDead_sound (b : Body) (f : FrameState)
    (m : MemoryState) (cm : CallerMemory) (id : LocalId) :
    (storageDead b f m cm id).Represents
      (evalStatementV2 b f m cm (.storageDead id)) := by
  unfold storageDead
  cases h : Trusted.MirSemantics.getElem? f.locals id with
  | none => exact Plan.represents_leaf _
  | some sl =>
    cases sl with
    | indirect mp =>
      dsimp only
      cases hz : Nat.beq id 0 with
      | true => exact Plan.represents_stuck _
      | false =>
        rw [ite_bool_false rfl]
        cases hw : Trusted.MirSemantics.setElem? f.locals id .dead with
        | none => exact Plan.represents_stuck _
        | some ls =>
          apply Plan.represents_require
          intro hd
          simp only [evalStatementV2, hz, h, hw, deallocateLocal, hd,
            ite_bool_false rfl]
          exact Plan.represents_leaf _
    | _ => exact Plan.represents_leaf _

@[expose] noncomputable def statement (b : Body) (f : FrameState)
    (m : MemoryState) (cm : CallerMemory) (last : Option Val) (st : StatementKind) :
    Plan Transition :=
  match st with
  | .storageDead id => storageDead b f m cm id
  | .assign ⟨id, []⟩ rv => assign b f m cm id rv (rhs b f m last rv)
  | _ => .leaf (evalStatementV2 b f m cm st)

theorem statement_sound (b : Body) (f : FrameState)
    (m : MemoryState) (cm : CallerMemory) (last : Option Val) (st : StatementKind) :
    (statement b f m cm last st).Represents (evalStatementV2 b f m cm st) := by
  cases st with
  | storageDead id => exact storageDead_sound _ _ _ _ _
  | assign dst rv =>
    cases dst with
    | mk id proj =>
      cases proj with
      | nil => exact assign_sound _ _ _ _ _ _ _ (rhs_sound _ _ _ _ _)
      | cons _ _ => exact Plan.represents_leaf _
  | _ => exact Plan.represents_leaf _

@[expose] noncomputable def term (p : Program) (b : Body) (bb : BasicBlock)
    (f : FrameState) (cs : List FrameState) (m : MemoryState)
    (cm : CallerMemory) (last : Option Val) : Plan Transition :=
  match bb.terminator with
  | .goto t => resume cs (.leaf (jumpToBlock f m cm t))
  | .call id args dst (some t) uw => push p b f cs m cm id args dst t uw
  | .return_ =>
    match cs with
    | [] =>
      .leaf (evalTerminatorV2 b bb f m cm p.panicStrategy
        p.hasLocalPanicHandler p.overflowChecks)
    | c :: rest =>
      pop p b bb f c rest m cm (afterFree m (deallocateFrameLocalsV2 m f.locals))
  | .coreCall op args ⟨id, []⟩ (some t) _ =>
    match p.panicStrategy with
    | .abort => resume cs (core b f m cm last op args id t)
    | .unwind => .stuck
  | .sysrootCall op args ⟨id, []⟩ (some t) uw =>
    resume cs (sysroot p b f m cm op args id t uw)
  | .switchInt op tgts => resume cs (switchBool b f m cm op tgts)
  | .assert op e msg t uw =>
    match p.panicStrategy with
    | .abort => resume cs (assertion p b f m cm op e msg t uw)
    | .unwind => .stuck
  | _ => .leaf (evalStepV2 p (stackStateV2 (f :: cs) cm m))

theorem term_sound (p : Program) (b : Body) (bb : BasicBlock)
    (f : FrameState) (cs : List FrameState) (m : MemoryState)
    (cm : CallerMemory) (last : Option Val)
    (hb : activeFrameBody p f = some b)
    (hbb : Trusted.MirSemantics.getElem? b.basicBlocks f.blockIdx = some bb)
    (hs : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (he : Nat.beq f.stmtIdx bb.statements.length = true) :
    (term p b bb f cs m cm last).Represents
      (evalStepV2 p (stackStateV2 (f :: cs) cm m)) := by
  unfold term
  cases ht : bb.terminator with
  | goto t =>
    simp only [evalStepV2, hb, hbb, hs, he, ht]
    apply resume_sound
    simp only [evalTerminatorV2, ht]
    exact Plan.represents_leaf _
  | call id args dst t uw =>
    cases t with
    | none => exact Plan.represents_leaf _
    | some t =>
      simp only [evalStepV2, hb, hbb, hs, he, ht]
      exact push_sound _ _ _ _ _ _ _ _ _ _ _
  | return_ =>
    simp only [evalStepV2, hb, hbb, hs, he, ht]
    cases cs with
    | nil => exact Plan.represents_leaf _
    | cons _ _ => exact pop_sound _ _ _ _ _ _ _ _ _
  | coreCall op args dst t uw =>
    cases dst with
    | mk id proj =>
      cases proj with
      | cons _ _ => exact Plan.represents_leaf _
      | nil =>
        cases t with
        | none => exact Plan.represents_leaf _
        | some t =>
          cases hp : p.panicStrategy with
          | unwind => exact Plan.represents_stuck _
          | abort =>
            have h := core_sound p b bb f m cm last op args id t uw ht
            rw [hp] at h
            cases cs with
            | nil =>
              simp only [evalStepV2, hb, hbb, hs, he, ht, hp]
              exact resume_sound [] h
            | cons c cs =>
              simp only [evalStepV2, hb, hbb, hs, he, ht, hp]
              cases uw <;> exact resume_sound (c :: cs) h
  | sysrootCall op args dst t uw =>
    cases dst with
    | mk id proj =>
      cases proj with
      | cons _ _ => exact Plan.represents_leaf _
      | nil =>
        cases t with
        | none => exact Plan.represents_leaf _
        | some t =>
          simp only [evalStepV2, hb, hbb, hs, he, ht]
          exact resume_sound _ (sysroot_sound _ _ _ _ _ _ _ _ _ _ _ ht)
  | switchInt op tgts =>
    simp only [evalStepV2, hb, hbb, hs, he, ht]
    exact resume_sound _ (switchBool_sound _ _ _ _ _ _ _ _ ht)
  | assert op e msg t uw =>
    cases hp : p.panicStrategy with
    | unwind => exact Plan.represents_stuck _
    | abort =>
      have h := assertion_sound p b bb f m cm op e msg t uw ht
      rw [hp] at h
      cases cs with
      | nil =>
        simp only [evalStepV2, hb, hbb, hs, he, ht, hp]
        exact resume_sound [] h
      | cons c cs =>
        simp only [evalStepV2, hb, hbb, hs, he, ht, hp]
        cases uw <;> exact resume_sound (c :: cs) h
  | _ => exact Plan.represents_leaf _

/-- Frame-local predictions for shared reads. Remember the promoted value
by source so a second borrow of the same slot can reuse it. Separately
record each reference local's prediction so interleaved borrows do not
overwrite one another. These hints carry no proof of validity. -/
structure BorrowHints where
  sources : List (LocalId × Val) := []
  refs : List (LocalId × Val) := []

@[expose] def lookupHint (id : LocalId) : List (LocalId × Val) → Option Val
  | [] => none
  | (i, v) :: rest => if Nat.beq i id then some v else lookupHint id rest

@[expose] def BorrowHints.forget (h : BorrowHints) (id : LocalId) : BorrowHints :=
  ⟨h.sources.filter (fun x => !Nat.beq id x.1),
    h.refs.filter (fun x => !Nat.beq id x.1)⟩

@[expose] def BorrowHints.bind (h : BorrowHints) (id : LocalId)
    (v : Option Val) : BorrowHints :=
  let fresh := h.forget id
  match v with
  | none => fresh
  | some x => { fresh with refs := (id, x) :: fresh.refs }

@[expose] def BorrowHints.forRhs (h : BorrowHints) : StatementKind → Option Val
  | .assign _ (.use (.copy ⟨id, [.deref]⟩)) => lookupHint id h.refs
  | _ => none

@[expose] def BorrowHints.forCall (h : BorrowHints) : TerminatorKind → Option Val
  | .coreCall _ [.move ⟨id, []⟩] _ _ _
  | .coreCall _ [.copy ⟨id, []⟩] _ _ _ => lookupHint id h.refs
  | _ => none

@[expose] noncomputable def advance (p : Program) (hints : BorrowHints)
    (s : State) :
    Plan Transition :=
  match s.frames with
  | [] => .stuck
  | f :: cs =>
    match activeFrameBody p f with
    | none => .stuck
    | some b =>
      match Trusted.MirSemantics.getElem? b.basicBlocks f.blockIdx with
      | none => .stuck
      | some bb =>
        match Trusted.MirSemantics.getElem? bb.statements f.stmtIdx with
        | some st =>
          resume cs (statement b f s.mem s.callerMem (hints.forRhs st) st)
        | none =>
          if Nat.beq f.stmtIdx bb.statements.length then
            term p b bb f cs s.mem s.callerMem (hints.forCall bb.terminator)
          else .stuck

theorem advance_sound (p : Program) (hints : BorrowHints) (s : State) :
    (advance p hints s).Represents (evalStepV2 p s) := by
  cases s with
  | mk fs cm m =>
    cases fs with
    | nil => exact Plan.represents_stuck _
    | cons f cs =>
      dsimp only [advance]
      cases hb : activeFrameBody p f with
      | none => exact Plan.represents_stuck _
      | some b =>
        dsimp only
        cases hbb : Trusted.MirSemantics.getElem? b.basicBlocks f.blockIdx with
        | none => exact Plan.represents_stuck _
        | some bb =>
          dsimp only
          cases hs : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx with
          | some st =>
            simp only [evalStepV2, hb, hbb, hs]
            exact resume_sound _ (statement_sound _ _ _ _ _ _)
          | none =>
            dsimp only
            cases he : Nat.beq f.stmtIdx bb.statements.length with
            | false => exact Plan.represents_stuck _
            | true => exact term_sound _ _ _ _ _ _ _ _ hb hbb hs he

/-- Cache a shared borrow's source before promotion changes its slot.
Discard overwritten bindings and clear the cache across frame changes.
Soundness quantifies over every possible cache, including stale entries. -/
@[expose] noncomputable def remember (p : Program) (h : BorrowHints)
    (s : State) : BorrowHints :=
  match s.frames with
  | [] => ⟨[], []⟩
  | f :: _ =>
    match activeFrameBody p f with
    | none => ⟨[], []⟩
    | some b =>
      match Trusted.MirSemantics.getElem? b.basicBlocks f.blockIdx with
      | none => ⟨[], []⟩
      | some bb =>
        match Trusted.MirSemantics.getElem? bb.statements f.stmtIdx with
        | some (.assign ⟨dst, []⟩ (.ref .shared ⟨id, []⟩)) =>
          match Trusted.MirSemantics.getElem? f.locals id with
          | some (.immediate (some v)) =>
            let fresh := h.bind dst (some v)
            { fresh with sources := (id, v) :: fresh.sources }
          | some (.indirect _) => h.bind dst (lookupHint id h.sources)
          | _ => h.forget dst
        | some (.assign ⟨dst, []⟩ (.use (.copy ⟨id, []⟩)))
        | some (.assign ⟨dst, []⟩ (.use (.move ⟨id, []⟩)))
        | some (.assign ⟨dst, []⟩ (.ref .shared ⟨id, [.deref]⟩)) =>
          h.bind dst (lookupHint id h.refs)
        | some (.assign ⟨id, []⟩ _) | some (.storageLive id)
        | some (.storageDead id) => h.forget id
        | some _ => h
        | none =>
          match bb.terminator with
          -- Only keep local numbers across known same-frame edges.
          -- Calls through pointers, vtables and adapters can enter a
          -- new body, and an unwind can leave more than one frame.
          | .goto _ | .switchInt _ _ | .assert _ _ _ _ _ => h
          | .coreCall _ _ ⟨id, []⟩ (some _) _
          | .sysrootCall _ _ ⟨id, []⟩ (some _) _ => h.forget id
          | _ => ⟨[], []⟩

/-- Stop before the current frame returns. A caller may reuse one proof of
a callee under many continuations by discharging the return separately. -/
@[expose] noncomputable def atReturn (p : Program) (s : State) : Bool :=
  match s.frames with
  | [] => false
  | f :: _ =>
    match activeFrameBody p f with
    | none => false
    | some b =>
      match Trusted.MirSemantics.getElem? b.basicBlocks f.blockIdx with
      | none => false
      | some bb =>
        match bb.terminator with
        | .return_ => Nat.beq f.stmtIdx bb.statements.length
        | _ => false

@[expose] noncomputable def segment (p : Program) (stop : State → Bool)
    (fuel : Nat) (s : State) : Plan Transition :=
  explore (advance p) (remember p) stop fuel ⟨[], []⟩ s

theorem segment_sound {p : Program} {s : State} {post : TerminalOut → Prop}
    {stop : State → Bool} {fuel : Nat}
    (h : (segment p stop fuel s).Holds (Continues p post)) :
    RunsV2 p post s :=
  explore_sound (advance_sound p) post fuel ⟨[], []⟩ s h

@[expose] noncomputable def run (p : Program) (fuel : Nat) (s : State) :
    Plan TerminalOut :=
  (segment p (fun _ => false) fuel s).bind finish

theorem run_sound {p : Program} {s : State} {post : TerminalOut → Prop}
    {fuel : Nat} (h : (run p fuel s).Holds post) : RunsV2 p post s :=
  segment_sound (finish_sound h)

end Anneal.MirSymExec.V2.ProgramExec
