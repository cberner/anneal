-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PlanSpec
import ReturnSequential

namespace Update.Machine.Caller.CallPush
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework

-- The active frame is about to make a direct call. The argument
-- list, destination and continuation all come from that instruction.
def Site {σ : Type} (e : Engine σ) (s : σ) (id : Nat) (args : List Operand)
    (dst : Place) (j : Nat) :=
  ∃ f b bb, e.active s = some f ∧ f.sysrootOp? = none ∧
    activeFrameBody e.program f = some b ∧ b.basicBlocks[f.blockIdx]? = some bb ∧
    f.stmtIdx = bb.statements.length ∧
    bb.terminator = .call id args dst (some j) .unreachable

-- A direct call may fail validation. On success it must enter the
-- indicated callee with the specified return place and target.
inductive Result {σ α : Type} (active : σ → Option FrameState)
    (depth : σ → Nat) (n id : Nat) (dst : Place) (j : Nat) :
    StepResult σ α → Prop where
  | fault {k} : Result active depth n id dst j (.fault k)
  | enter {y f} : active y = some f → depth y = n + 1 →
    f.sysrootOp? = none → f.defId = id → f.blockIdx = 0 → f.stmtIdx = 0 →
    f.retDst? = some dst → f.retTarget? = some j →
    Result active depth n id dst j (.step y)

def Law {σ : Type} (e : Engine σ) :=
  ∀ {s id args dst j}, Site e s id args dst j →
    Result e.active e.depth (e.depth s) id dst j (e.tick s)

variable {p : Program} {facts : TbProgramMeta} {b cb : Body}
    {id j : Nat} {args : List Operand} {dst : Place}

private theorem plain {f : FrameState} {rest : List FrameState}
    {mem : MemoryState} {cm : CallerMemory} :
    Result (fun s : State => s.frames.head?) (fun s => s.frames.length)
      (rest.length + 1) id dst j
      (evalCallV2 p b f rest mem cm id args dst (some j) .unreachable) := by
  unfold evalCallV2 evalCallWithV2
  repeat' first
    | exact .fault
    | exact .enter rfl rfl rfl rfl rfl rfl rfl rfl
    | dsimp only
    | split

private abbrev Tagged {α : Type} :=
  @Result StateTb α (fun s => s.frames.head?.map FrameTb.frame)
    (fun s => s.frames.length)

private theorem taggedEntry {f : FrameTb} {rest : List FrameTb} {s : StateTb}
    {typed : List (MirTy × Val)} {tags : List TbTagVal} :
    Tagged (rest.length + 1) id dst j
      (tbContinueStep (enterCalleeTb facts p f rest s id cb typed tags dst (some j))) := by
  unfold enterCalleeTb
  repeat' first
    | exact .fault
    | exact .enter rfl rfl rfl rfl rfl rfl rfl rfl
    | dsimp only
    | split

private theorem tagged {f : FrameTb} {rest : List FrameTb} {s : StateTb} :
    Tagged (rest.length + 1) id dst j
      (evalCallTb facts p b f rest s id args dst (some j) .unreachable) := by
  unfold evalCallTb evalCallWithTb
  repeat' first
    | exact .fault
    | exact taggedEntry
    | dsimp only
    | split

private noncomputable def seq (p : Program) : Engine State :=
  ⟨p, initStateV2 p, fun s => s.frames.head?,
    fun s => s.frames.length, evalStepV2 p, State.mem, argumentsV2 p,
    fun s => s.frames[1]?⟩

private theorem ordinary (p : Program) : Law (seq p) := by
  intro s id args dst j site
  obtain ⟨f, body, bb, head, _, got, atPc, stop, call⟩ := site
  change s.frames.head? = some f at head
  change activeFrameBody p f = some body at got
  cases stack : s.frames with
  | nil => rw [stack] at head; cases head
  | cons g rest =>
    rw [stack] at head
    cases Option.some.inj head
    change Result (fun s : State => s.frames.head?) (fun s => s.frames.length)
      s.frames.length id dst j (evalStepV2 p s)
    simp only [evalStepV2, stack, got, standardIndex, atPc, stop,
      List.getElem?_eq_none (Nat.le_refl _), Nat.beq_refl, ite_true, call]
    exact plain

private noncomputable def tb (p : Program) (facts : TbProgramMeta) : Engine StateTb :=
  ⟨p, initStateTbWith p facts, fun s => s.frames.head?.map FrameTb.frame,
    fun s => s.frames.length, evalStepTbWith p facts 0, StateTb.mem, argumentsTb p,
    suspendedTb⟩

private theorem borrowsLaw (p : Program) (facts : TbProgramMeta) :
    Law (tb p facts) := by
  intro s id args dst j site
  obtain ⟨f, body, bb, head, _, got, atPc, stop, call⟩ := site
  change s.frames.head?.map FrameTb.frame = some f at head
  change activeFrameBody p f = some body at got
  cases stack : s.frames with
  | nil => rw [stack] at head; cases head
  | cons g rest =>
    rw [stack] at head
    change some g.frame = some f at head
    cases Option.some.inj head
    change Tagged s.frames.length id dst j (evalStepTbWith p facts 0 s)
    have before : Tagged s.frames.length id dst j
        (evalStepTbWithState p facts 0 s) := by
      simp only [evalStepTbWithState, stack, got, standardIndex, atPc, stop,
        List.getElem?_eq_none (Nat.le_refl _), Nat.beq_refl, ite_true, call]
      exact tagged
    unfold evalStepTbWith
    generalize evalStepTbWithState p facts 0 s = step at before ⊢
    cases before with
    | fault => exact .fault
    | enter active depth regular name pc i place next =>
      exact .enter active depth regular name pc i place next

theorem installed {σ : Type} {e : Engine σ} (actual : Plan.Installed id e) :
    Law e := by
  cases actual with
  | ordinary => exact ordinary { WriteSeq.program with entryDefId := id }
  | tagged =>
    exact borrowsLaw { WriteMir.program with entryDefId := id } WriteMir.tbProgramMeta

variable {σ : Type} {e : Engine σ} {h : Service σ} {x y : σ}

private theorem noReturn (law : Law e) (site : Site e x id args dst j)
    (out : Out) (tick : e.tick x = .done (.returned out)) : False := by
  have valid := law site
  rw [tick] at valid
  cases valid

private theorem entered (law : Law e) (site : Site e x id args dst j)
    (tick : e.tick x = .step y) :
    e.depth y = e.depth x + 1 ∧ Here e id 0 0 y ∧
      ∃ f, e.active y = some f ∧ f.retDst? = some dst ∧ f.retTarget? = some j := by
  have valid := law site
  rw [tick] at valid
  cases valid with
  | enter active depth regular name pc i place next =>
    exact ⟨depth, ⟨_, active, regular, name, pc, i⟩, _, active, place, next⟩

-- Passive calls can run or receive a service reply. In either case
-- they cannot pop the current frame.
theorem stays (law : Law e) (site : Site e x id args dst j) :
    Stays e h x := by
  refine ⟨noReturn law site, ?_⟩
  intro y step
  cases step with
  | tick tick =>
    rw [(entered law site tick).1]
    exact Nat.le_succ _
  | external call _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, depth⟩ := call
    exact Nat.le_of_eq depth.symm

-- A private helper cannot be replaced by a service, including a
-- reply to a different call in an earlier block.
def Internal (e : Engine σ) (id : Nat) :=
  (e.program.bodies[id]?).map (fun b => b.isExternal) = some false

private theorem disjoint {other} (site : Site e x id args dst j)
    (internal : Internal e id) (call : Called e x y other) : False := by
  obtain ⟨f, b, bb, head, _, body, block, _, op⟩ := site
  obtain ⟨g, c, cc, _, _, _, h, _, load, pc, _, invoke, foreign, _⟩ := call
  cases Option.some.inj (head.symm.trans h)
  cases Option.some.inj (body.symm.trans load)
  cases Option.some.inj (block.symm.trans pc)
  cases op.symm.trans invoke
  cases Option.some.inj (internal.symm.trans foreign)

theorem push (law : Law e) (site : Site e x id args dst j)
    (internal : Internal e id) :
    Moves e h x fun y => e.tick x = .step y ∧ e.depth y = e.depth x + 1 ∧
      Here e id 0 0 y ∧ ∃ f, e.active y = some f ∧
        f.retDst? = some dst ∧ f.retTarget? = some j := by
  refine ⟨noReturn law site, ?_⟩
  intro y step
  cases step with
  | tick tick => exact ⟨tick, entered law site tick⟩
  | external call _ => exact False.elim (disjoint site internal call)

end Update.Machine.Caller.CallPush
