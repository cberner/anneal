-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CallerReplay

namespace Update.Machine.Caller
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Public

variable {σ τ : Type} {e : Engine σ} {id : Nat} {m : Call.Method}
    {b : Direct.Instance} {init : Regs} {before : τ} {q : Schedule}
    {db : Direct.Backend τ} {post : τ → Result → Prop}

-- Derive the entry depth and active frame from successful initialization,
-- before specializing the program to either public method.
def Rooted (e : Engine σ) (id : Nat) :=
  ∀ input x, e.initial input x → e.depth x = 1 ∧ Here e id 0 0 x

private theorem passed {α : Type} {condition : Prop} [Decidable condition]
    {bad : FaultKind} {next : Except FaultKind α} {v : α}
    (h : (if condition then Except.error bad else next) = Except.ok v) :
    next = Except.ok v := by
  split at h
  · cases h
  · exact h

private theorem ordinary {p : Program} {input : Query} {x : State}
    (boot : initStateV2 p input = .ok x) :
    x.frames.length = 1 ∧ ∃ f, x.frames.head? = some f ∧ f.sysrootOp? = none ∧
      f.defId = p.entryDefId ∧ f.blockIdx = 0 ∧ f.stmtIdx = 0 := by
  unfold initStateV2 at boot
  have check := passed (passed boot)
  split at check
  · cases check
  · repeat' replace check := passed check
    cases check
    exact ⟨rfl, _, rfl, rfl, rfl, rfl, rfl⟩

private theorem tagged {p : Program} {t : TbProgramMeta} {input : Query} {x : StateTb}
    (boot : initStateTbWith p t input = .ok x) :
    x.frames.length = 1 ∧ ∃ f, x.frames.head?.map FrameTb.frame = some f ∧
      f.sysrootOp? = none ∧ f.defId = p.entryDefId ∧
      f.blockIdx = 0 ∧ f.stmtIdx = 0 := by
  unfold initStateTbWith at boot
  dsimp only at boot
  repeat' split at boot
  all_goals cases boot
  all_goals exact ⟨rfl, _, rfl, rfl, rfl, rfl, rfl⟩

theorem initialSeq : Rooted (sequential id) id :=
  fun _ _ boot => ordinary (p := (sequential id).program) boot

theorem initialTb : Rooted (borrows id) id :=
  fun _ _ boot => tagged (p := (borrows id).program)
    (t := WriteMir.tbProgramMeta) boot

theorem certified (origin : Rooted e id)
    (serves : Memory.Serves e id m b init db before q post) :
    Certified e id m b init db before q post := by
  refine ⟨replay, ?_⟩
  intro a pages reply input ready
  unfold Prepared at ready
  cases boot : e.boot input with
  | error => rw [boot] at ready; cases ready
  | ok x =>
    rw [boot] at ready
    obtain ⟨state, owner, args, root, blocks⟩ := ready
    obtain ⟨depth, here⟩ := origin input x boot
    obtain ⟨⟨out, run⟩, all⟩ := serves { a with service := serve e reply } pages input x
      ⟨boot, depth, state, here, owner, args, root, one, blocks⟩
    obtain ⟨n, done⟩ := finite (f := reply) run
    refine ⟨out, n, ?_, ?_, all out run⟩
    · intro k
      unfold invoke
      rw [boot]
      exact done k
    · intro k v got
      unfold invoke at got
      rw [boot] at got
      have saved : execute e reply k x = some v := got
      obtain ⟨bound, result⟩ := finite (sound saved)
      have h := result n
      rw [Nat.add_comm, done] at h
      exact (Option.some.inj h).symm

end Update.Machine.Caller
