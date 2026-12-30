-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReturnPosition

namespace Update.Machine.Caller
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Public PageLog

variable {σ τ : Type} {e : Engine σ} {h : Service σ} {start x y z : σ}
    {id pc i d : Nat} {a : Adapter σ τ} {out : Out}

theorem standardIndex {α : Type} (xs : List α) (i : Nat) :
    Trusted.MirSemantics.getElem? xs i = xs[i]? := by
  induction xs generalizing i with
  | nil => rfl
  | cons _ _ ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private noncomputable def machine (p : Program) : Engine State :=
  ⟨p, initStateV2 p, fun s => s.frames.head?,
    fun s => s.frames.length, evalStepV2 p, State.mem, argumentsV2 p,
    fun s => s.frames[1]?⟩

private theorem carried {p : Program} {s : State} {f : FrameState}
    {rest : List FrameState} {n} (pos : Position (machine p) id pc i n s)
    (frames : s.frames = f :: rest) {v} (motion : Ordinary f v) :
    AfterStatement (machine p) s id pc i n (attachCallers rest v) := by
  have before : (machine p).active s = some f := by
    change s.frames.head? = some f
    rw [frames]
    rfl
  cases motion with
  | failed => cases rest <;> exact .failed
  | @advanced y g data move =>
    cases rest with
    | nil =>
      refine .advanced ?_ (shifted pos before ?_ move)
      · change y.frames.length = s.frames.length
        rw [frames, data]
        rfl
      · change y.frames.head? = some g
        rw [data]
        rfl
    | cons h t =>
      refine .advanced ?_ (shifted pos before ?_ move)
      · change (y.frames ++ h :: t).length = s.frames.length
        rw [frames, data]
        rfl
      · change (y.frames ++ h :: t).head? = some g
        rw [data]
        rfl

private theorem ordinarySteps (p : Program) : Statements (machine p) := by
  constructor
  · intro id pc x here
    obtain ⟨f, active, _, _, label, _⟩ := show Here _ _ _ _ _ from here
    change x.frames.head? = some f at active
    cases frames : x.frames with
    | nil => rw [frames] at active; cases active
    | cons g rest =>
      rw [frames] at active
      change some g = some f at active
      have eq := Option.some.inj active
      subst f
      cases body : activeFrameBody p g with
      | none =>
        right
        change evalStepV2 p x = _
        simp only [evalStepV2, frames, body]
      | some b =>
        cases block : b.basicBlocks[g.blockIdx]? with
        | none =>
          right
          change evalStepV2 p x = _
          simp only [evalStepV2, frames, body, standardIndex, block]
        | some bb =>
          rw [label] at block
          exact .inl ⟨_, here, g, b, bb, (by change x.frames.head? = _; rw [frames]; rfl),
            body, block, rfl⟩
  · intro id pc i n x pos lt
    obtain ⟨⟨other, active, _, _, loc, index⟩, f, b, bb, head, body, block, len⟩ :=
      show Position _ _ _ _ _ _ from pos
    have same := Option.some.inj (head.symm.trans active)
    subst other
    change x.frames.head? = some f at head
    change activeFrameBody p f = some b at body
    cases frames : x.frames with
    | nil => rw [frames] at head; cases head
    | cons g rest =>
      rw [frames] at head
      change some g = some f at head
      have eq := Option.some.inj head
      subst f
      have room : g.stmtIdx < bb.statements.length := by rw [index, len]; exact lt
      change AfterStatement _ _ _ _ _ _ (evalStepV2 p x)
      simp only [evalStepV2, frames, body, standardIndex, loc, block, List.getElem?_eq_getElem room]
      exact carried pos frames (sequentialMotion b g _ _ _)

theorem sequentialSteps (id : Nat) : Statements (sequential id) :=
  ordinarySteps { WriteSeq.program with entryDefId := id }

end Update.Machine.Caller
