-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ExitRead
import PlanSpec
import ReturnSequential

namespace Update.Machine.Caller.CallPop
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework

-- The interpreter resumes a direct call from the suspended frame.
-- At child exit the adapter checks the saved call site and return
-- link. Neither unrelated caller locals nor the state after the
-- pop appear in this check.
structure Link (f g : FrameState) (id pc dst j : Nat) : Prop where
  result : f.retDst? = some ⟨dst, []⟩
  target : f.retTarget? = some j
  ordinary : g.sysrootOp? = none
  name : g.defId = id
  position : g.blockIdx = pc

variable {σ : Type} {e : Engine σ} {x : σ}
    {id pc dst j name : Nat} {args : List Operand}

private theorem linked (ok : parked e id pc dst j x = true) :
    ∃ f g, e.active x = some f ∧ e.suspended x = some g ∧ Link f g id pc dst j := by
  unfold parked at ok
  split at ok
  · rename_i f g active saved
    split at ok
    · rename_i r target place next user
      simp only [Bool.and_eq_true, Nat.beq_eq] at ok
      obtain ⟨⟨⟨rfl, rfl⟩, nm⟩, slot⟩ := ok
      exact ⟨f, g, active, saved, place, next, user, nm, slot⟩
    · cases ok
  · cases ok

inductive Result {σ α : Type} (active : σ → Option FrameState)
    (depth : σ → Nat) (n id j : Nat) : StepResult σ α → Prop where
  | fault {k} : Result active depth n id j (.fault k)
  | pop {y g} : active y = some g → n = depth y + 1 →
    g.sysrootOp? = none → g.defId = id → g.blockIdx = j → g.stmtIdx = 0 →
    Result active depth n id j (.step y)

variable {p : Program} {body parent : Body} {block term : BasicBlock}
    {f g : FrameState}

-- Recover the original call through the parent's own program
-- counter. Cases with a library continuation never enter this rule.
private theorem locate (source : p.bodies[id]? = some parent)
    (pos : parent.basicBlocks[pc]? = some term) (link : Link f g id pc dst j) :
    activeFrameBody p g = some parent ∧
      Trusted.MirSemantics.getElem? parent.basicBlocks g.blockIdx = some term := by
  rw [activeFrameBody, link.ordinary, link.position, link.name, standardIndex,
    standardIndex, source, pos]
  exact ⟨rfl, rfl⟩

private theorem plain {rest : List FrameState} {mem : MemoryState} {cm : CallerMemory}
    (link : Link f g id pc dst j) (source : p.bodies[id]? = some parent)
    (pos : parent.basicBlocks[pc]? = some term)
    (direct : term.terminator = .call name args ⟨dst, []⟩ (some j) .unreachable) :
    Result (fun s : State => s.frames.head?) (fun s => s.frames.length)
      (rest.length + 2) id j (evalReturnToCallerV2 p body block f g rest mem cm) := by
  obtain ⟨got, atPc⟩ := locate source pos link
  unfold evalReturnToCallerV2
  repeat' first
    | exact .fault
    | exact .pop rfl rfl link.ordinary link.name rfl rfl
    | rw [link.result, link.target]
    | rw [got]
    | rw [atPc]
    | rw [direct]
    | dsimp only
    | split

private theorem tagged {facts : TbProgramMeta} {child caller : FrameTb}
    {rest : List FrameTb} {s : StateTb}
    (link : Link child.frame caller.frame id pc dst j) (plain : caller.pending = none)
    (source : p.bodies[id]? = some parent) (pos : parent.basicBlocks[pc]? = some term) :
    Result (fun x : StateTb => x.frames.head?.map FrameTb.frame)
      (fun x => x.frames.length) (rest.length + 2) id j
      (evalReturnToCallerTb facts p body block child caller rest s) := by
  obtain ⟨got, atPc⟩ := locate source pos link
  unfold evalReturnToCallerTb
  repeat' first
    | exact .fault
    | exact .pop rfl rfl link.ordinary link.name rfl rfl
    | rw [link.result, link.target, got]
    | rw [atPc]
    | rw [plain]
    | dsimp only
    | split

def Law (e : Engine σ) :=
  ∀ {s id pc dst j name args parent term}, ReturnsAt e name s →
    parked e id pc dst j s = true → e.program.bodies[id]? = some parent →
    parent.basicBlocks[pc]? = some term →
    term.terminator = .call name args ⟨dst, []⟩ (some j) .unreachable →
    Result e.active e.depth (e.depth s) id j (e.tick s)

private theorem ordinary {s : State} (active : s.frames.head? = some f)
    (saved : s.frames[1]? = some g) (link : Link f g id pc dst j)
    (got : activeFrameBody p f = some body)
    (atPc : body.basicBlocks[f.blockIdx]? = some block)
    (stop : f.stmtIdx = block.statements.length) (ret : block.terminator = .return_)
    (source : p.bodies[id]? = some parent) (pos : parent.basicBlocks[pc]? = some term)
    (direct : term.terminator = .call name args ⟨dst, []⟩ (some j) .unreachable) :
    Result (fun x : State => x.frames.head?) (fun x => x.frames.length)
      s.frames.length id j (evalStepV2 p s) := by
  cases stack : s.frames with
  | nil => rw [stack] at active; cases active
  | cons a tail =>
    rw [stack] at active saved
    cases Option.some.inj active
    cases tail with
    | nil => cases saved
    | cons b rest =>
      cases Option.some.inj saved
      simp only [evalStepV2, stack, got, standardIndex, atPc, stop,
        List.getElem?_eq_none (Nat.le_refl _), Nat.beq_refl, ite_true]
      rw [ret]
      exact plain link source pos direct

private theorem borrowing {s : StateTb} (facts : TbProgramMeta)
    (active : s.frames.head?.map FrameTb.frame = some f) (saved : suspendedTb s = some g)
    (link : Link f g id pc dst j) (got : activeFrameBody p f = some body)
    (source : p.bodies[id]? = some parent) (pos : parent.basicBlocks[pc]? = some term)
    (atPc : body.basicBlocks[f.blockIdx]? = some block)
    (stop : f.stmtIdx = block.statements.length) (ret : block.terminator = .return_) :
    Result (fun x : StateTb => x.frames.head?.map FrameTb.frame)
      (fun x => x.frames.length) s.frames.length id j (evalStepTbWith p facts 0 s) := by
  have kept : Result (fun x : StateTb => x.frames.head?.map FrameTb.frame)
      (fun x => x.frames.length) s.frames.length id j
      (evalStepTbWithState p facts 0 s) := by
    cases stack : s.frames with
    | nil => rw [stack] at active; cases active
    | cons a tail =>
      rw [stack] at active
      change some a.frame = some f at active
      cases Option.some.inj active
      rw [suspendedTb, stack] at saved
      cases tail with
      | nil => cases saved
      | cons b rest =>
        dsimp only at saved
        split at saved
        · rename_i none
          cases Option.some.inj saved
          simp only [evalStepTbWithState, stack, got, standardIndex, atPc, stop,
            List.getElem?_eq_none (Nat.le_refl _), Nat.beq_refl, ite_true]
          rw [ret]
          exact tagged link none source pos
        · cases saved
  unfold evalStepTbWith
  generalize evalStepTbWithState p facts 0 s = row at kept ⊢
  cases kept with
  | fault => exact .fault
  | pop h d user nm pos start => exact .pop h d user nm pos start

theorem installed {entry : Nat} (actual : Plan.Installed entry e) : Law e := by
  intro s id pc dst j name args parent term atEnd ok source pos direct
  obtain ⟨f, body, block, active, _, _, got, atPc, stop, ret⟩ := atEnd
  obtain ⟨child, caller, same, saved, link⟩ := linked ok
  cases Option.some.inj (active.symm.trans same)
  cases actual with
  | ordinary =>
    exact ordinary (s := s) (p := { WriteSeq.program with entryDefId := entry })
      active saved link got atPc stop ret source pos direct
  | tagged =>
    exact borrowing (s := s) (p := { WriteMir.program with entryDefId := entry })
      WriteMir.tbProgramMeta active saved link got source pos atPc stop ret

theorem moves {h : Service σ} (law : Law e)
    (atEnd : ReturnsAt e name x) (ok : parked e id pc dst j x = true)
    (source : e.program.bodies[id]? = some parent)
    (pos : parent.basicBlocks[pc]? = some term)
    (direct : term.terminator = .call name args ⟨dst, []⟩ (some j) .unreachable) :
    Moves e h x fun y => e.tick x = .step y ∧ e.depth x = e.depth y + 1 ∧
      Here e id j 0 y := by
  have step := law atEnd ok source pos direct
  constructor
  · intro out tick
    rw [tick] at step
    cases step
  intro y go
  cases go with
  | external call _ => exact False.elim (ReturnSlot.noCall atEnd call)
  | tick tick =>
    rw [tick] at step
    cases step with
    | pop head depth user nm which idx =>
      exact ⟨tick, depth, _, head, user, nm, which, idx⟩

end Update.Machine.Caller.CallPop
