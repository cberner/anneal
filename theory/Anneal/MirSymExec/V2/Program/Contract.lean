-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirSymExec.V2.Program.Link
public import Anneal.MirSymExec.V2.Program.Arguments

public section

/-!
# Calls and entry points

A call contract works for every invocation of a body in the same program.
Use it within a larger execution or instantiate it at the root. The entry
rule also checks initialization and relates a terminating run to the
trusted behavior and postcondition predicates.
-/

namespace Anneal.MirSymExec.V2.ProgramExec

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp

@[expose] noncomputable def reached (id : DefId) (s : State) : Bool :=
  match s.frames with
  | f :: _ => Nat.beq f.defId id
  | [] => false

/-- A summary for a particular set of arguments and initial memory.
The continuation contains every suspended frame, so stopping at a call
does not entail a fresh memory or an empty stack. -/
@[expose] def Contract (p : Program) (id : DefId) (b : Body)
    (cm : CallerMemory) (m : MemoryState) (vs : List Val)
    (out : TerminalOut) : Prop :=
  ∀ link post, Accepts p link post out →
    RunsV2 p post (enter link id b cm m vs)

theorem invoke {p : Program} {id : DefId} {b : Body}
    {cm : CallerMemory} {m : MemoryState} {vs : List Val} {out : TerminalOut}
    {cs : List FrameState} {dst : Option Place} {t : Option BasicBlockId}
    {post : TerminalOut → Prop}
    (h : Contract p id b cm m vs out)
    (k : Accepts p ⟨cs, dst, t⟩ post out) :
    RunsV2 p post (stackStateV2 (callFrameV2 id 0 0
      (initLocalsLoop b vs 0 b.locals) dst t :: cs) cm m) :=
  h _ _ k

/-- Release one shared spill at `StorageDead`. The readability premise
identifies the source type, value and layout in the generated obligation. -/
theorem Restored.release {cm : CallerMemory} {m : MemoryState}
    (hm : Restored cm m) {ty : MirTy} {v : Val} {l : LayoutData}
    (_h : Readable ty v l) :
    let mem := spill m ty v l
    let freed := deallocateStack mem (address m)
    freed = .ok (afterFree mem freed) ∧ Restored cm (afterFree mem freed) := by
  have hd := deallocate_extend hm.2.1 l (stored ty v)
  refine ⟨afterFree_ok hd, ?_⟩
  unfold spill
  rw [afterFree_eq hd]
  exact hm.extend_dead _ _

@[expose] def Establishes (p : Program) (id : DefId) (b : Body)
    (model : Query → Option TerminalOut) : Prop :=
  Trusted.MirSemantics.getElem? p.bodies id = some b ∧
  BodyStaticAdmittedV2 p b = true ∧
  ∀ q, ValidEntryArgsV2 b q →
    WellFormedV2 (entryProgForBody p id) q ∧
      ∃ out, model q = some out ∧
        BehaviorV2 (entryProgForBody p id) q out ∧
        ¬ DivergesV2 (entryProgForBody p id) q ∧
        SatisfiesPostV2 (entryProgForBody p id) q (fun o => o = out)

theorem Establishes.safe {p : Program} {id : DefId} {b : Body}
    {model : Query → Option TerminalOut} (h : Establishes p id b model)
    {pre : Query → Prop} : BodyVerifiedV2 p id b pre :=
  ⟨h.1, h.2.1, fun q hv _ => (h.2.2 q hv).1⟩

/-- Recognize an entry whose concrete static checks reduce and whose
arguments need neither raw pointer exposure nor dynamic dispatch. This
equation must hold for all queries, including ill-typed arguments. It is
checked by reduction on the actual program and body. -/
@[expose] def PlainEntry (p : Program) (id : DefId) (b : Body) : Prop :=
  ∀ q, initStateV2 (entryProgForBody p id) q =
    let ts := (b.locals.drop 1).take b.argumentCount
    let m := entryMemoryWithCaller q.callerMem
    if !validCallerMemory q.callerMem then .error .unsupported
    else if !checkArgsMatchV2 q.args ts then .error .unsupported
    else if !refsValidInMemList m ts q.args ||
        !spansPairwiseDisjoint (valueAccessSpansList m ts q.args) then
      .error .undefined
    else .ok (enter root id b q.callerMem m q.args)

theorem PlainEntry.init {p : Program} {id : DefId} {b : Body} {q : Query}
    (h : PlainEntry p id b) (hq : ValidEntryArgsV2 b q) :
    initStateV2 (entryProgForBody p id) q =
      .ok (enter root id b q.callerMem (entryMemoryWithCaller q.callerMem)
        q.args) := by
  let ⟨hc, ha, hr, hd, _⟩ := hq
  rw [h q]
  dsimp only
  rw [hc, ha, hr, hd]
  rfl

/-- Prove an entry specification by running the whole program from each
valid argument list. A client that reuses a callee summary can instead
supply the stronger contract to `by_contract`. -/
theorem by_entry {p : Program} {id : DefId} {b : Body}
    {model : Query → Option TerminalOut}
    (hb : Trusted.MirSemantics.getElem? p.bodies id = some b)
    (hadm : BodyStaticAdmittedV2 p b = true)
    (hinit : PlainEntry p id b)
    (h : ∀ q, ValidEntryArgsV2 b q →
      ∃ out, model q = some out ∧
        RunsV2 (entryProgForBody p id) (fun o => o = out)
          (enter root id b q.callerMem (entryMemoryWithCaller q.callerMem)
            q.args)) :
    Establishes p id b model := by
  refine ⟨hb, hadm, ?_⟩
  intro q hq
  let ⟨out, he, hr⟩ := h q hq
  have hi := hinit.init hq
  let ⟨_, hex⟩ := execProgV2_of_runsV2 hi hr
  let ⟨hw, hbeh, hndiv, hpost⟩ := spec_and_behaviorV2_of_exec_eq hex
  exact ⟨hw, out, he, hbeh, hndiv, hpost _ rfl⟩

theorem by_contract {p : Program} {id : DefId} {b : Body}
    {model : Query → Option TerminalOut}
    (hb : Trusted.MirSemantics.getElem? p.bodies id = some b)
    (hadm : BodyStaticAdmittedV2 p b = true)
    (hinit : PlainEntry p id b)
    (h : ∀ q, ValidEntryArgsV2 b q →
      ∃ out, model q = some out ∧ Contract (entryProgForBody p id) id b q.callerMem
        (entryMemoryWithCaller q.callerMem) q.args out) :
    Establishes p id b model := by
  apply by_entry hb hadm hinit
  intro q hq
  let ⟨out, he, hr⟩ := h q hq
  exact ⟨out, he, hr root (fun o => o = out) (accepts_root rfl)⟩

/-- Pass the caller's result through a direct call with the same abort
condition. On success, resume at the actual successor with the returned
value in the destination local. On failure there is no resumed frame. -/
theorem checked_direct {p : Program} {body calleeBody : Body}
    {post : TerminalOut → Prop} {link : Link} {fuel : Nat}
    {n : Nat} {w : IntWidth} {ret result : Val}
    {frame : FrameState} {callers : List FrameState} {mem mem1 : MemoryState}
    {cm : CallerMemory} {callee : DefId} {args : List Operand} {lid : Nat}
    {t : BasicBlockId} {dstTy retTy : MirTy}
    {typedArgs : List (MirTy × Val)} {vals : List Val}
    {locals1 ls : List LocalSlot}
    {u : UnwindAction} {v : Option Val} {bb : BasicBlock}
    (hArgs : PlainArgs mem1
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) vals)
    (contract : Contract p callee calleeBody cm mem1 vals
      (if n < intWidthModulus w then .returned ⟨ret, cm⟩ else .aborted cm))
    (h : Accepts p link post (if n < intWidthModulus w then
      .returned ⟨result, cm⟩ else .aborted cm))
    (hDst : Trusted.MirSemantics.getElem? body.locals lid = some dstTy)
    (hCallee : Trusted.MirSemantics.getElem? p.bodies callee = some calleeBody)
    (hAdm : bodyCallAdmittedV2 calleeBody = true)
    (hRet : Trusted.MirSemantics.getElem? calleeBody.locals 0 = some retTy)
    (hBeq : MirTy.beq retTy dstTy = true)
    (hEval : evalArgOperandsV2 body.locals frame.locals mem args =
      .ok (typedArgs, locals1, mem1))
    (hVals : argValues typedArgs = vals)
    (hTyped : typedArgsMatchV2 typedArgs
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) = true)
    (hU : (match u with
      | .cleanup _ => false
      | .continue_ | .unreachable | .terminate => true) = true)
    (hMv : moveDefinitelyDisjoint args ⟨lid, []⟩ = true)
    (hInPlace : callInPlaceArgsV2 frame.locals args = false)
    (hDstMem : localIsIndirectV2 frame.locals lid = false)
    (hLive : Trusted.MirSemantics.getElem? locals1 lid =
      some (.immediate v))
    (hNoDyn : tyListHasDynV2
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) = false)
    (hVt : ((p.vtables.isEmpty && calleeBody.vtables.isEmpty) ||
      vtableDescListBeq calleeBody.vtables p.vtables) = true)
    (hb : activeFrameBody p { frame with locals := locals1 } = some body)
    (hbb : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (ht : bb.terminator = .call callee args ⟨lid, []⟩ (some t) u)
    (he : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hw : Trusted.MirSemantics.setElem? locals1 lid (.immediate (some ret)) =
      some ls)
    (hv : checkValV2 ret dstTy = true)
    (next : ∀ m, Restored cm m → n < intWidthModulus w →
      Accepts p link post (.returned ⟨result, cm⟩) →
      (segment p (atReturn p) fuel (stackStateV2
        ({ frame with blockIdx := t, stmtIdx := 0, locals := ls } :: callers)
        cm m)).Holds (Continues p post)) :
    let s := stackStateV2 (callFrameV2 callee 0 0
      (initLocalsLoop calleeBody vals 0 calleeBody.locals)
      (some ⟨lid, []⟩) (some t) :: { frame with locals := locals1 } :: callers)
      cm mem1
    copyChecks (evalCallV2 p body frame callers mem cm callee args
      ⟨lid, []⟩ (some t) u = .step s ∧ RunsV2 p post s)
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) vals := by
  apply copy_checks hArgs.types
  refine ⟨evalCallV2_ok_imm hDst hCallee hAdm hRet hBeq hEval hVals hTyped
    hArgs.types hArgs.refs hArgs.disjoint rfl hU hMv hInPlace hDstMem
    hLive hNoDyn hVt, ?_⟩
  apply invoke contract
  cases Nat.lt_or_ge n (intWidthModulus w) with
  | inr hlarge =>
    rw [ite_eq_right (Nat.not_lt_of_ge hlarge)] at h
    rw [ite_eq_right (Nat.not_lt_of_ge hlarge)]
    exact (show post (.aborted cm) from h)
  | inl hf =>
    rw [ite_eq_left hf] at h
    rw [ite_eq_left hf]
    apply accepts_direct hb hbb ht hDst he hv hLive hw
    intro m hm
    exact segment_sound (next m hm hf h)

/-- Transport the expected Boolean through a test on which it depends. -/
theorem return_branch {p : Program} {k : Link} {post : TerminalOut → Prop}
    {cm : CallerMemory} {b : Bool} {yes no : Plan Transition}
    (f : Bool → Bool) (h : Accepts p k post (.returned ⟨.bool (f b), cm⟩))
    (t : b = true → Accepts p k post (.returned ⟨.bool (f true), cm⟩) →
      yes.Holds (Continues p post))
    (e : b = false → Accepts p k post (.returned ⟨.bool (f false), cm⟩) →
      no.Holds (Continues p post)) :
    (Plan.branch b yes no).Holds (Continues p post) := by
  cases b with
  | true => exact t rfl h
  | false => exact e rfl h

end Anneal.MirSymExec.V2.ProgramExec
