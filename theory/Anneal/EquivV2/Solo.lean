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
public import Init.Data.List.Basic
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.AutoV2.Step
public import Anneal.AutoV2.StepCall
public import Anneal.EquivV2.Core
public import Anneal.EquivV2.Facts
public import Anneal.EquivV2.Jump
public import Anneal.EquivV2.Ops
public import Anneal.EquivV2.Reads
public import Anneal.EquivV2.Nums
public import Anneal.EquivV2.Silent

public section

/-!
# Steps of one side alone (`Anneal.EquivV2.Solo`)

While memory stays unchanged, one body can run ahead of the other one. `solo`
finds the next step of one side, and `solo_ok` proves it for a step that does
not fault.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- One side of a comparison: before block `t`, or in block `bb` before the
statements `rest`. -/
inductive Cur where
  | enter (t : BasicBlockId) (σ : List Loc)
  | run (bb : BasicBlock) (rest : List StatementKind) (σ : List Loc)

/-- What one side does next, if it does not need the other side:
- `starts bb σ`: it enters a block. This is not a step.
- `next es c`: it takes one step to `c`.
- `split cs σ`: it branches.
- `check es n b t σ`: it goes on to `t` if entry `n` is `b`, and panics
  otherwise.
- `reads calm op as d k t σ`: it calls the core operation `op`, which leaves
  memory unchanged. If this does not panic, it goes on to `t` with the result,
  of type `d`, in local `k`. It does not panic if `calm` holds.
- `panics uw`, `fails`: it always panics, or has undefined behavior.
- `waits`: it needs the other side, or is not supported. -/
inductive Solo where
  | starts (bb : BasicBlock) (σ : List Loc)
  | next (es : List Entry) (c : Cur)
  | split (cs : List (List Entry × BasicBlockId)) (σ : List Loc)
  | check (es : List Entry) (n : Nat) (b : Bool) (uw : UnwindAction)
      (t : BasicBlockId) (σ : List Loc)
  | reads (calm : Bool) (op : CoreCallOp) (as : List Operand) (d : MirTy)
      (k : LocalId) (uw : UnwindAction) (t : BasicBlockId) (σ : List Loc)
  | panics (uw : UnwindAction)
  | fails
  | waits

/-- Whether an entry has the result of a call of the core operation `op`. -/
@[expose] noncomputable def callIs (op : CoreCallOp) (as : List Operand)
    (d : MirTy) (e : Entry) : Bool :=
  match e.mem with
  | true => false
  | false =>
    match e.call with
    | some (op', as') =>
      coreEq op' op && (listEq operandEq as' as && MirTy.beq e.ty d)
    | none => false

/-- The entry with the result of a call of the core operation `op`. -/
@[expose] noncomputable def findCall (op : CoreCallOp) (as : List Operand)
    (d : MirTy) (es : List Entry) (n : Nat) : Option Nat :=
  firstEntry (callIs op as d) es n

/-- The entry of the argument, if `op` returns its argument. -/
@[expose] noncomputable def idCall (op : CoreCallOp) (as : List Operand)
    (d : MirTy) (es : List Entry) : Option Nat :=
  match isId op, as with
  | true, [.copy ⟨n, []⟩] =>
    match nth es n with
    | some e =>
      match !e.mem && MirTy.beq e.ty d with
      | true => some n
      | false => none
    | none => none
  | _, _ => none

/-- `Solo` for a call of a core operation that leaves memory unchanged. -/
@[expose] noncomputable def soloRead (tys : List MirTy) (es : List Entry)
    (σ : List Loc) (op : CoreCallOp) (ops : List Operand) (dst : Place)
    (t : BasicBlockId) (uw : UnwindAction) : Solo :=
  match readsOnly op || Nat.blt 0 (arity op) with
  | false => .waits
  | true =>
    match coreArgs tys es σ op ops dst with
    | none => .waits
    | some (as, d, σ') =>
      let calm := calmCall es op as
      match calm || readsOnly op with
      | false => .waits
      | true =>
        match idCall op as d es with
        | some n => .next es (.enter t (putAt dst.localId (.at n) σ'))
        | none =>
          match findCall op as d es 0 with
          | some n => .next es (.enter t (putAt dst.localId (.at n) σ'))
          | none => .reads calm op as d dst.localId uw t σ'

/-- `Solo` for a terminator. -/
@[expose] noncomputable def soloTerm (tys : List MirTy) (es : List Entry)
    (σ : List Loc) : TerminatorKind → Solo
  | .goto t => .next es (.enter t σ)
  | .switchInt discr targets =>
    match readEntry es σ discr with
    | none => .waits
    | some (es', n, js) =>
      match branchCases es' n targets with
      | some cs => .split cs (takeOut js σ)
      | none => .waits
  | .assert cond expected _ t uw =>
    match readEntry es σ cond with
    | some (es', n, js) => .check es' n expected uw t (takeOut js σ)
    | none => .waits
  | .drop pl t _ =>
    match pl.projection, nth tys pl.localId,
        nth σ pl.localId with
    | [], some ty, some l =>
      match !tyNeedsDropV2 ty && isOpen es l, startLoc es ty with
      | true, some (es', l') => .next es' (.enter t (putAt pl.localId l' σ))
      | _, _ => .waits
    | _, _, _ => .waits
  | .coreCall op ops dst t uw =>
    match t with
    | some t => soloRead tys es σ op ops dst t uw
    | none =>
      match op with
      | .panicAbort => .panics uw
      | _ => .waits
  | .unreachable | .unsupported => .fails
  | _ => .waits

/-- `Solo` for one side. It does not enter the blocks in `stops`. -/
@[expose] noncomputable def solo (body : Body) (stops : List BasicBlockId)
    (es : List Entry) : Cur → Solo
  | .enter t σ =>
    match isIn t stops, Trusted.MirSemantics.getElem? body.basicBlocks t with
    | false, some bb => .starts bb σ
    | _, _ => .waits
  | .run bb (stmt :: rest) σ =>
    match silentStmt body.locals es σ stmt with
    | some (es', σ') => .next es' (.run bb rest σ')
    | none => .waits
  | .run bb [] σ => soloTerm body.locals es σ bb.terminator

/-- `c` describes a frame that runs `body`. -/
@[expose] def Cur.Ok (p : Program) (body : Body) (es : List Entry)
    (ρ : List LocalSlot) (frame : FrameState) : Cur → Prop
  | .enter t σ => activeFrameBody p frame = some body ∧ frame.blockIdx = t ∧
      frame.stmtIdx = 0 ∧ Tracks body.locals frame.locals σ (tysOf es) ρ
  | .run bb rest σ => At p frame body bb rest ∧
      Tracks body.locals frame.locals σ (tysOf es) ρ

/-- The frames return to the same place. -/
structure SameRet (f f' : FrameState) : Prop where
  dst : f'.retDst? = f.retDst?
  target : f'.retTarget? = f.retTarget?

/-- One side takes a step that leaves memory unchanged, and then `c` describes
its frame. -/
structure Stepped (vt : List VTableDesc) (p : Program) (body : Body)
    (frame : FrameState) (callers : List FrameState) (cm : CallerMemory)
    (m : MemoryState) (es : List Entry) (ρ : List LocalSlot)
    (es' : List Entry) (c : Cur) (ρ' : List LocalSlot) (frame' : FrameState) :
    Prop where
  step : evalStepV2 p ⟨frame :: callers, cm, m⟩ =
    .step ⟨frame' :: callers, cm, m⟩
  ret : SameRet frame frame'
  table : TableOk vt m es' ρ'
  tys : Grows (tysOf es) (tysOf es')
  slots : Grows ρ ρ'
  cur : c.Ok p body es' ρ' frame'

/-- What `solo` says about the next step. -/
@[expose] def Solo.Ok (vt : List VTableDesc) (p : Program) (body : Body)
    (frame : FrameState) (callers : List FrameState) (cm : CallerMemory)
    (m : MemoryState) (es : List Entry) (ρ : List LocalSlot) : Solo → Prop
  | .starts bb σ => (Cur.run bb bb.statements σ).Ok p body es ρ frame
  | .next es' c =>
    ∃ ρ' frame', Stepped vt p body frame callers cm m es ρ es' c ρ' frame'
  | .split cs σ => ∃ es' t ρ' frame', (es', t) ∈ cs ∧
      Stepped vt p body frame callers cm m es ρ es' (.enter t σ) ρ' frame'
  | .check es' n b uw t σ => ∃ ρ' b',
      Trusted.MirSemantics.getElem? ρ' n =
        some (.immediate (some (.bool b'))) ∧
      TableOk vt m es' ρ' ∧
      ((b' = b ∧ ∃ frame', Stepped vt p body frame callers cm m es ρ es'
          (.enter t σ) ρ' frame') ∨
        (b' = !b ∧ ∃ frame', evalStepV2 p ⟨frame :: callers, cm, m⟩ =
          AutoV2.afterPanic p body frame' callers m cm uw))
  | .reads calm op as d k uw t σ =>
    (∃ v frame', Calls vt m (tysOf es) ρ d op as v ∧ checkValV2 v d = true ∧
      evalStepV2 p ⟨frame :: callers, cm, m⟩ =
        .step ⟨frame' :: callers, cm, m⟩ ∧ SameRet frame frame' ∧
      ∀ {n : Nat} {es' : List Entry} {ρ' : List LocalSlot},
        Grows (tysOf es) (tysOf es') → Grows ρ ρ' →
        Trusted.MirSemantics.getElem? (tysOf es') n = some d →
        Trusted.MirSemantics.getElem? ρ' n = some (.immediate (some v)) →
        (Cur.enter t (putAt k (.at n) σ)).Ok p body es' ρ' frame') ∨
    (calm = false ∧ ∃ frame', evalStepV2 p ⟨frame :: callers, cm, m⟩ =
      AutoV2.afterPanic p body frame' callers m cm uw)
  | .panics uw => ∃ frame' m', evalStepV2 p ⟨frame :: callers, cm, m⟩ =
      AutoV2.afterPanic p body frame' callers m' cm uw
  | .fails => False
  | .waits => True

theorem Cur.Ok.grow {p : Program} {body : Body} {es es' : List Entry}
    {ρ ρ' : List LocalSlot} {frame : FrameState} {c : Cur}
    (h : c.Ok p body es ρ frame) (hT : Grows (tysOf es) (tysOf es'))
    (hR : Grows ρ ρ') : c.Ok p body es' ρ' frame := by
  induction c with
  | enter t σ => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.grow hT hR⟩
  | run bb rest σ => exact ⟨h.1, h.2.grow hT hR⟩

section
variable {vt : List VTableDesc} {p : Program} {body : Body}
  {frame : FrameState} {callers : List FrameState} {cm : CallerMemory}
  {m : MemoryState} {es : List Entry} {ρ : List LocalSlot} {bb : BasicBlock}
  {σ : List Loc}

/-- A frame that jumped is before its new block. -/
theorem jumped_ok (h : AutoV2.AtTerm p frame body bb) {es' : List Entry}
    {σ' : List Loc} {ls' ρ' : List LocalSlot}
    (hN : Next vt m body.locals es ρ es' σ' ls' ρ') {t : BasicBlockId}
    (hStep : evalStepV2 p ⟨frame :: callers, cm, m⟩ =
      .step (AutoV2.jumpState frame callers ls' m cm t)) :
    Stepped vt p body frame callers cm m es ρ es' (.enter t σ') ρ'
      { frame with locals := ls', blockIdx := t, stmtIdx := 0 } :=
  ⟨hStep, ⟨rfl, rfl⟩, hN.ok, hN.tys, hN.slots, h.code, rfl, rfl, hN.tracks⟩

/-- A terminator other than a call, a return, an assertion, or a core call. -/
theorem step_plain (h : AutoV2.AtTerm p frame body bb)
    (ht : (∃ pl t uw, bb.terminator = .drop pl t uw) ∨
      bb.terminator = .unreachable ∨ bb.terminator = .unsupported) :
    evalStepV2 p ⟨frame :: callers, cm, m⟩ =
      attachCallers callers (evalTerminatorV2 body bb frame m cm
        p.panicStrategy p.hasLocalPanicHandler p.overflowChecks) := by
  unfold evalStepV2
  dsimp only
  rw [h.code]
  dsimp only
  rw [h.block]
  dsimp only
  rw [h.done, h.idx]
  exact match ht with
  | .inl ⟨pl, t, uw, ht⟩ => by rw [ht]; rfl
  | .inr (.inl ht) => by rw [ht]; rfl
  | .inr (.inr ht) => by rw [ht]; rfl

theorem attach_fault (k : FaultKind) :
    attachCallers callers (.fault k) = .fault k := by
  induction callers <;> rfl

/-- Dropping a local whose type needs no drop empties it. -/
theorem drop_inv (h : AutoV2.AtTerm p frame body bb) {k : LocalId}
    {t : BasicBlockId} {uw : UnwindAction}
    (ht : bb.terminator = .drop ⟨k, []⟩ t uw)
    (hN : NoFault p ⟨frame :: callers, cm, m⟩) {ty : MirTy}
    (hty : Trusted.MirSemantics.getElem? body.locals k = some ty)
    (hd : tyNeedsDropV2 ty = false) {o : Option Val}
    (hs : Trusted.MirSemantics.getElem? frame.locals k =
      some (.immediate o)) :
    ∃ ls', Trusted.MirSemantics.setElem? frame.locals k (liveUninitSlot ty) =
        some ls' ∧ evalStepV2 p ⟨frame :: callers, cm, m⟩ =
          .step (AutoV2.jumpState frame callers ls' m cm t) := by
  have hE := step_plain (callers := callers) (cm := cm) (m := m) h
    (.inl ⟨_, _, _, ht⟩)
  unfold evalTerminatorV2 at hE
  rw [ht] at hE
  dsimp only at hE
  rw [hty, hs] at hE
  dsimp only at hE
  induction hS : !(isSupportedV2LocalTy ty || isPairCursorV2 ty ||
      isRecordIntoIter ty || isPathCursor ty || isBorrowingVectorV2 ty ||
      isServiceBufferV2 ty) with
  | true =>
    rw [hS] at hE
    exact absurd (hE.trans (attach_fault _)) (hN _)
  | false =>
    rw [hS, hd] at hE
    change _ = attachCallers callers
      (match Trusted.MirSemantics.setElem? frame.locals k
          (liveUninitSlot ty) with
        | some locals1 =>
          jumpToBlock { frame with locals := locals1 } m cm t
        | none => .fault .unsupported) at hE
    induction hSet : Trusted.MirSemantics.setElem? frame.locals k
        (liveUninitSlot ty) with
    | none =>
      rw [hSet] at hE
      exact absurd (hE.trans (attach_fault _)) (hN _)
    | some ls' =>
      rw [hSet] at hE
      exact ⟨ls', rfl, hE.trans (AutoV2.attach_jump ls' t)⟩

/-- What a call into the panic runtime does if it does not fault. -/
theorem panicCall_inv (h : AutoV2.AtTerm p frame body bb)
    {ops : List Operand} {dst : Place} {uw : UnwindAction}
    (ht : bb.terminator = .coreCall .panicAbort ops dst none uw)
    (hN : NoFault p ⟨frame :: callers, cm, m⟩) :
    ∃ frame' m', evalStepV2 p ⟨frame :: callers, cm, m⟩ =
      AutoV2.afterPanic p body frame' callers m' cm uw := by
  have hEdge : AutoV2.panicEdge bb.terminator = some uw := by rw [ht]; rfl
  have hFault : ∀ {k : FaultKind},
      evalTerminatorV2 body bb frame m cm p.panicStrategy
        p.hasLocalPanicHandler p.overflowChecks = .fault k →
      (p.panicStrategy = .unwind →
        evalUnwindableTermWithCallersV2 p body bb frame callers m cm =
          .fault k) → False :=
    fun h1 h2 => hN _ (term_fault h hEdge h1 h2)
  exact match dst, ht with
  | ⟨k, q :: ps⟩, ht => (hFault (k := .unsupported)
      (by unfold evalTerminatorV2; rw [ht]; rfl)
      (fun hps => by
        unfold evalUnwindableTermWithCallersV2; rw [hps, ht]; rfl)).elim
  | ⟨k, []⟩, ht => by
    have hOther : (∀ sl, Trusted.MirSemantics.getElem? body.locals k =
          some .never → Trusted.MirSemantics.getElem? frame.locals k =
            some sl → AutoV2.SlotLive sl → False) → False := by
      intro hNo
      refine hFault (k := .unsupported) ?_ fun hps => ?_
      · unfold evalTerminatorV2
        rw [ht]
        change (match Trusted.MirSemantics.getElem? body.locals k,
          Trusted.MirSemantics.getElem? frame.locals k with
          | some .never, some (.immediate _)
          | some .never, some (.indirect _) => _
          | _, _ => _) = _
        induction h1 : Trusted.MirSemantics.getElem? body.locals k with
        | none => rfl
        | some ty =>
          induction h2 : Trusted.MirSemantics.getElem? frame.locals k with
          | none => cases ty <;> rfl
          | some sl =>
            cases ty with
            | never =>
              induction sl with
              | immediate o => exact (hNo _ h1 h2 trivial).elim
              | indirect o => exact (hNo _ h1 h2 trivial).elim
              | _ => rfl
            | _ => rfl
      · unfold evalUnwindableTermWithCallersV2
        rw [hps, ht]
        change (match Trusted.MirSemantics.getElem? body.locals k,
          Trusted.MirSemantics.getElem? frame.locals k with
          | some .never, some (.immediate _)
          | some .never, some (.indirect _) => _
          | _, _ => _) = _
        induction h1 : Trusted.MirSemantics.getElem? body.locals k with
        | none => rfl
        | some ty =>
          induction h2 : Trusted.MirSemantics.getElem? frame.locals k with
          | none => cases ty <;> rfl
          | some sl =>
            cases ty with
            | never =>
              induction sl with
              | immediate o => exact (hNo _ h1 h2 trivial).elim
              | indirect o => exact (hNo _ h1 h2 trivial).elim
              | _ => rfl
            | _ => rfl
    have hMain : ∀ sl, Trusted.MirSemantics.getElem? body.locals k =
          some .never → Trusted.MirSemantics.getElem? frame.locals k =
            some sl → AutoV2.SlotLive sl →
        ∃ frame' m', evalStepV2 p ⟨frame :: callers, cm, m⟩ =
          AutoV2.afterPanic p body frame' callers m' cm uw := by
      intro sl h1 h2 h3
      induction hA : evalArgOperandsV2 body.locals frame.locals m ops with
      | error e =>
        refine (hFault (k := e) ?_ fun hps => ?_).elim
        · unfold evalTerminatorV2
          rw [ht]
          dsimp only
          rw [h1, h2]
          induction sl with
          | immediate o => dsimp only; rw [hA]; rfl
          | indirect o => dsimp only; rw [hA]; rfl
          | _ => induction h3
        · unfold evalUnwindableTermWithCallersV2
          rw [hps, ht]
          dsimp only
          rw [h1, h2]
          induction sl with
          | immediate o => dsimp only; rw [hA]; rfl
          | indirect o => dsimp only; rw [hA]; rfl
          | _ => induction h3
      | ok q =>
        exact match q, hA with
        | (args, ls1, m1), hA => by
          induction hV : validatePanicAbortArgs m1 args with
          | error e =>
            refine (hFault (k := e) ?_ fun hps => ?_).elim
            · unfold evalTerminatorV2
              rw [ht]
              dsimp only
              rw [h1, h2]
              induction sl with
              | immediate o => dsimp only; rw [hA]; dsimp only; rw [hV]; rfl
              | indirect o => dsimp only; rw [hA]; dsimp only; rw [hV]; rfl
              | _ => induction h3
            · unfold evalUnwindableTermWithCallersV2
              rw [hps, ht]
              dsimp only
              rw [h1, h2]
              induction sl with
              | immediate o => dsimp only; rw [hA]; dsimp only; rw [hV]; rfl
              | indirect o => dsimp only; rw [hA]; dsimp only; rw [hV]; rfl
              | _ => induction h3
          | ok u =>
            exact ⟨_, _, AutoV2.step_panicCall h ht rfl h1 h2 h3 hA hV⟩
    induction h1 : Trusted.MirSemantics.getElem? body.locals k with
    | none =>
      exact (hOther fun _ h _ _ => by rw [h1] at h; injection h).elim
    | some ty =>
      induction h2 : Trusted.MirSemantics.getElem? frame.locals k with
      | none =>
        exact (hOther fun _ _ h _ => by rw [h2] at h; injection h).elim
      | some sl =>
        have hNever : (ty = .never → AutoV2.SlotLive sl → False) → False :=
          fun hNo => hOther fun sl' h3 h4 h5 => by
            rw [h1] at h3
            rw [h2] at h4
            injection h3 with h3
            injection h4 with h4
            subst h4
            exact hNo h3 h5
        cases ty with
        | never =>
          induction sl with
          | immediate o => exact hMain _ h1 h2 trivial
          | indirect o => exact hMain _ h1 h2 trivial
          | _ => exact (hNever fun _ hc => hc).elim
        | _ => exact (hNever fun hc => by injection hc).elim

theorem silent_plain {tys : List MirTy} {stmt : StatementKind}
    {q : List Entry × List Loc} (h : silentStmt tys es σ stmt = some q) :
    isPlain stmt = true := by
  induction stmt <;> first | rfl | injection h

theorem findCall_ok {op : CoreCallOp} {as : List Operand} {d : MirTy}
    {es : List Entry} {n r : Nat} (h : findCall op as d es n = some r) :
    ∃ i e, r = n + i ∧ Trusted.MirSemantics.getElem? es i = some e ∧
      e.mem = false ∧ e.call = some (op, as) ∧ e.ty = d := by
  exact match firstEntry_ok h with
  | ⟨i, e, h1, h2, h3⟩ => by
    unfold callIs at h3
    induction hM : e.mem with
    | true => rw [hM] at h3; injection h3
    | false =>
      induction hC : e.call with
      | none => rw [hM, hC] at h3; injection h3
      | some q =>
        exact match q, hC with
        | (op', as'), hC => by
          rw [hM, hC] at h3
          dsimp only at h3
          have hO := coreEq_sound (bool_and_left h3)
          have h4 := bool_and_right h3
          have hA := listEq_sound operandEq_sound (bool_and_left h4)
          have hT := AutoV2.mirTy_beq_sound _ _ (bool_and_right h4)
          subst hO
          subst hA
          exact ⟨i, e, h1, h2, hM, hC, hT⟩

/-- What `idCall` finds is the argument. -/
theorem idCall_ok (hT : TableOk vt m es ρ) {op : CoreCallOp}
    {as : List Operand} {d : MirTy} {n : Nat}
    (h : idCall op as d es = some n) {vs : List (MirTy × Val)}
    (hArgs : evalArgOperandsV2 (tysOf es) ρ m as = .ok (vs, ρ, m)) :
    ∃ v, Trusted.MirSemantics.getElem? (tysOf es) n = some d ∧
      Trusted.MirSemantics.getElem? ρ n = some (.immediate (some v)) ∧
      coreRun vt m op vs d ≠ .panicked ∧ ∀ {w : Val} {m' : MemoryState},
        coreRun vt m op vs d = .ok w m' → w = v ∧ m' = m := by
  unfold idCall at h
  induction hI : isId op with
  | false => rw [hI] at h; injection h
  | true =>
    rw [hI] at h
    exact match as, h, hArgs with
    | [], h, _ => by injection h
    | .constant _ :: _, h, _ => by injection h
    | .move _ :: _, h, _ => by injection h
    | .copy ⟨_, _ :: _⟩ :: _, h, _ => by injection h
    | .copy ⟨_, []⟩ :: _ :: _, h, _ => by injection h
    | [.copy ⟨n', []⟩], h, hArgs => by
      dsimp only at h
      induction he : Trusted.MirSemantics.getElem? es n' with
      | none => rw [nth_eq, he] at h; injection h
      | some e =>
        rw [nth_eq, he] at h
        dsimp only at h
        induction hb : !e.mem && MirTy.beq e.ty d with
        | false => rw [hb] at h; injection h
        | true =>
          rw [hb] at h
          injection h with h
          subst h
          have hM := bool_not_true_eq_false (bool_and_left hb)
          have hTy := AutoV2.mirTy_beq_sound _ _ (bool_and_right hb)
          exact match hT.slot he with
          | ⟨s, h1, h2⟩ => by
            unfold Entry.Ok at h2
            rw [hM] at h2
            exact match h2 with
            | ⟨v, h3, _⟩ => by
              subst h3
              have hVs : vs = [(e.ty, v)] := by
                unfold evalArgOperandsV2 at hArgs
                have hR := readPlace_imm (tys := tysOf es) m false h1
                rw [tysOf_get he] at hR
                change (match readPlaceV2 (tysOf es) ρ m false ⟨n', []⟩ with
                  | .error k => Except.error k
                  | .ok (_, none, _, _) => .error .undefined
                  | .ok (ty, some v, locals1, mem1) =>
                    match evalArgOperandsV2 (tysOf es) locals1 mem1 [] with
                    | .error k => .error k
                    | .ok (vs, locals2, mem2) =>
                      .ok ((ty, v) :: vs, locals2, mem2)) = _ at hArgs
                rw [hR] at hArgs
                dsimp only at hArgs
                induction hS : unsupportedLocalReadV2 false e.ty with
                | true => rw [hS] at hArgs; injection hArgs
                | false =>
                  rw [hS] at hArgs
                  injection hArgs with hArgs
                  injection hArgs with hArgs _
                  exact hArgs.symm
              have hId := isId_ok (vt := vt) (m := m) (args := vs) (d := d) hI
              refine ⟨v, ?_, h1, hId.1.noPanic, fun hO =>
                ⟨hId.2 hVs hO, hId.1.keeps _ _ hO⟩⟩
              rw [← hTy]
              exact tysOf_get he

/-- What `soloRead` says about a core call is true. -/
theorem soloRead_ok (hV : body.vtables = vt) (h : AutoV2.AtTerm p frame body bb)
    (hT : TableOk vt m es ρ)
    (hTr : Tracks body.locals frame.locals σ (tysOf es) ρ)
    (hN : NoFault p ⟨frame :: callers, cm, m⟩) {op : CoreCallOp}
    {ops : List Operand} {dst : Place} {t : BasicBlockId} {uw : UnwindAction}
    (ht : bb.terminator = .coreCall op ops dst (some t) uw) :
    (soloRead body.locals es σ op ops dst t uw).Ok vt p body frame callers cm m
      es ρ := by
  unfold soloRead
  induction readsOnly op || Nat.blt 0 (arity op) with
  | false => exact trivial
  | true =>
  dsimp only
  induction hq : coreArgs body.locals es σ op ops dst with
  | none => exact trivial
  | some q =>
  exact match q, dst, ht, hq with
  | (as, d, σ'), ⟨k, ps⟩, ht, hq => by
    dsimp only
    induction hR : calmCall es op as || readsOnly op with
    | false => exact trivial
    | true =>
    have hProj : ps = [] := match coreArgs_inv hq with
      | ⟨_, _, _, _, _, h2, _⟩ => h2
    subst hProj
    dsimp only
    exact match coreArgs_ok (callers := callers) (cm := cm) hV h ht hT hTr hq
        hN with
    | ⟨vs, hArgs, hOut⟩ => by
      have hCalm : calmCall es op as = true →
          Calm m (coreRun vt m op vs d) := fun hC =>
        calmCall_ok hT hC (hArgs _ _ (Grows.refl _) (Grows.refl _)) d
      have hKeep : Keeps m (coreRun vt m op vs d) := by
        induction hC : calmCall es op as with
        | true => exact (hCalm hC).keeps
        | false => rw [hC] at hR; exact readsOnly_ok hR
      induction hI : idCall op as d es with
      | some n =>
        exact match idCall_ok hT hI
            (hArgs _ _ (Grows.refl _) (Grows.refl _)) with
        | ⟨w, h1, h2, h3, h4⟩ => by
          exact match hOut with
          | .inr ⟨hO, _⟩ => absurd hO h3
          | .inl ⟨v, m', ls', hO, hv, hStep, hPut⟩ => by
            have h5 := h4 hO
            have h6 := h5.1
            have h7 := h5.2
            subst h6
            subst h7
            exact ⟨ρ, _, hStep, ⟨rfl, rfl⟩, hT, Grows.refl _, Grows.refl _,
              h.code, rfl, rfl, hPut (Grows.refl _) (Grows.refl _) h1 h2⟩
      | none =>
      dsimp only
      induction hF : findCall op as d es 0 with
      | none =>
        exact match hOut with
        | .inl ⟨v, m', ls', hO, hv, hStep, hPut⟩ => by
          have hm := hKeep v m' hO
          subst hm
          exact .inl ⟨v, _, ⟨vs, hO, hArgs⟩, hv, hStep, ⟨rfl, rfl⟩,
            fun hτ hρ hTy hSlot => ⟨h.code, rfl, rfl, hPut hτ hρ hTy hSlot⟩⟩
        | .inr ⟨hO, hStep⟩ => by
          refine .inr ⟨?_, hStep⟩
          induction hC : calmCall es op as with
          | false => rfl
          | true => exact ((hCalm hC).noPanic hO).elim
      | some n =>
        exact match findCall_ok hF with
        | ⟨i, e, h1, h2, h3, h4, h5⟩ => by
          rw [Nat.zero_add] at h1
          subst h1
          subst h5
          exact match hT.slot h2 with
          | ⟨s, h6, h7⟩ => by
            unfold Entry.Ok at h7
            rw [h3] at h7
            exact match h7 with
            | ⟨w, h8, _, _, _, h9⟩ => by
              subst h8
              exact match h9 h4 with
              | ⟨vs', hO', hArgs'⟩ => by
                have hSame := hArgs' _ _ (Grows.refl _) (Grows.refl _)
                rw [hArgs _ _ (Grows.refl _) (Grows.refl _)] at hSame
                injection hSame with hSame
                injection hSame with hSame _
                subst hSame
                exact match hOut with
                | .inr ⟨hO, _⟩ => by rw [hO] at hO'; injection hO'
                | .inl ⟨v, m', ls', hO, hv, hStep, hPut⟩ => by
                  rw [hO] at hO'
                  injection hO' with hv' hm
                  subst hv'
                  subst hm
                  exact ⟨ρ, _, hStep, ⟨rfl, rfl⟩, hT, Grows.refl _,
                    Grows.refl _, h.code, rfl, rfl,
                    hPut (Grows.refl _) (Grows.refl _) (tysOf_get h2) h6⟩

/-- What `soloTerm` says about a terminator is true. -/
theorem soloTerm_ok (hV : body.vtables = vt) (h : AutoV2.AtTerm p frame body bb)
    (hT : TableOk vt m es ρ)
    (hTr : Tracks body.locals frame.locals σ (tysOf es) ρ)
    (hN : NoFault p ⟨frame :: callers, cm, m⟩) :
    (soloTerm body.locals es σ bb.terminator).Ok vt p body frame callers cm m
      es ρ := by
  have hSame : Next vt m body.locals es ρ es σ frame.locals ρ :=
    ⟨hT, hTr, Grows.refl _, Grows.refl _⟩
  induction ht : bb.terminator with
  | goto t => exact ⟨ρ, _, jumped_ok h hSame (AutoV2.step_goto h ht)⟩
  | switchInt discr targets =>
    unfold soloTerm
    dsimp only
    induction hr : readEntry es σ discr with
    | none => exact trivial
    | some q =>
      exact match q, hr with
      | (es', n, js), hr => by
        dsimp only
        induction hc : branchCases es' n targets with
        | none => exact trivial
        | some cs =>
          have hK : ∀ {v : Val} {ls1 : List LocalSlot} {m1 : MemoryState},
              evalPrimitiveOperandV2 body.locals frame.locals m discr =
                .ok (v, ls1, m1) →
              (∃ sv, v = .scalar sv) ∨ ∃ b, v = .bool b := by
            intro v ls1 m1 he
            exact match readEntry_ok hT hTr hr he with
            | ⟨_, ρ', hR⟩ => (branchCases_ok hR.ok hR.value hc).1
          exact match switch_inv h ht hN hK with
          | ⟨v, ls1, m1, t, he, hB, hStep⟩ => by
            exact match readEntry_ok hT hTr hr he with
            | ⟨hm, ρ', hR⟩ => by
              subst hm
              exact match (branchCases_ok hR.ok hR.value hc).2 hB with
              | ⟨es2, h1, h2, h3⟩ => by
                refine ⟨es2, t, ρ', _, h1, jumped_ok h
                  (ls' := ls1) (σ' := takeOut js σ) ⟨h2, ?_, ?_, hR.slots⟩
                    hStep⟩
                · rw [h3]; exact hR.tracks
                · rw [h3]; exact hR.tys
  | assert cond expected msg t uw =>
    unfold soloTerm
    dsimp only
    induction hr : readEntry es σ cond with
    | none => exact trivial
    | some q =>
      exact match q, hr with
      | (es', n, js), hr => by
        exact match assert_inv h ht hN with
        | ⟨b, ls1, m1, he, hStep⟩ => by
          exact match readEntry_ok hT hTr hr he with
          | ⟨hm, ρ', hR⟩ => by
            subst hm
            refine ⟨ρ', b, hR.value, hR.ok, ?_⟩
            exact match hStep with
            | .inl ⟨h1, h2⟩ => .inl ⟨h1, _, jumped_ok h hR.toNext h2⟩
            | .inr ⟨h1, h2⟩ => .inr ⟨h1, _, h2⟩
  | drop pl t uw =>
    exact match pl, ht with
    | ⟨k, _ :: _⟩, _ => trivial
    | ⟨k, []⟩, ht => by
      unfold soloTerm
      dsimp only
      rw [nth_eq, nth_eq]
      induction hty : Trusted.MirSemantics.getElem? body.locals k with
      | none => exact trivial
      | some ty =>
        induction hl : Trusted.MirSemantics.getElem? σ k with
        | none => exact trivial
        | some l =>
          dsimp only
          induction hb : !tyNeedsDropV2 ty && isOpen es l with
          | false => exact trivial
          | true =>
            induction hq : startLoc es ty with
            | none => exact trivial
            | some q =>
              exact match q, hq with
              | (es', l'), hq => by
                exact match isOpen_ok hT hTr hl (bool_and_right hb),
                    startLoc_ok (tys := body.locals) hT hq with
                | ⟨o, ho⟩, ⟨ρ', h3, h4, h5, h6⟩ => by
                  exact match drop_inv h ht hN hty
                      (bool_not_true_eq_false (bool_and_left hb)) ho with
                  | ⟨ls', hSet, hStep⟩ => ⟨ρ', _, jumped_ok h
                      ⟨h3, (hTr.grow h4 h5).put hSet
                        (h6 hty (AutoV2.setElem?_some hSet).1), h4, h5⟩
                      hStep⟩
  | unreachable =>
    refine hN .undefined ?_
    rw [step_plain h (.inr (.inl ht))]
    unfold evalTerminatorV2
    rw [ht]
    exact attach_fault _
  | unsupported =>
    refine hN .unsupported ?_
    rw [step_plain h (.inr (.inr ht))]
    unfold evalTerminatorV2
    rw [ht]
    exact attach_fault _
  | coreCall op ops dst t uw =>
    induction t with
    | some t => exact soloRead_ok hV h hT hTr hN ht
    | none =>
      induction op with
      | panicAbort => exact panicCall_inv h ht hN
      | _ => exact trivial
  | _ => exact trivial

/-- What `solo` says about one side is true. -/
theorem solo_ok (hV : body.vtables = vt) {stops : List BasicBlockId} {c : Cur}
    (hT : TableOk vt m es ρ) (hc : c.Ok p body es ρ frame)
    (hN : NoFault p ⟨frame :: callers, cm, m⟩) :
    (solo body stops es c).Ok vt p body frame callers cm m es ρ := by
  induction c with
  | enter t σ =>
    unfold solo
    dsimp only
    induction hs : isIn t stops with
    | true => exact trivial
    | false =>
      induction hb : Trusted.MirSemantics.getElem? body.basicBlocks t with
      | none => exact trivial
      | some bb =>
        exact match hc with
        | ⟨h1, h2, h3, h4⟩ => by
          refine ⟨⟨h1, by rw [h2]; exact hb, by rw [h3]; rfl, ?_⟩, h4⟩
          rw [h3]
          exact Nat.zero_le _
  | run bb rest σ =>
    cases rest with
    | nil => exact soloTerm_ok hV hc.1.term hT hc.2 hN
    | cons stmt rest =>
      unfold solo
      dsimp only
      induction hs : silentStmt body.locals es σ stmt with
      | none => exact trivial
      | some q =>
        exact match q, hs with
        | (es', σ'), hs => by
          exact match stmt_inv hc.1 (silent_plain hs) hN with
          | ⟨s', he, hStep⟩ => by
            exact match silent_ok cm hV hT hc.2 hs he with
            | ⟨ls', ρ', h1, h2⟩ => by
              subst h1
              exact ⟨ρ', _, hStep, ⟨rfl, rfl⟩, h2.ok, h2.tys, h2.slots,
                hc.1.next ls', h2.tracks⟩

end

end Anneal.EquivV2
