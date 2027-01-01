-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReturnMotion

namespace Update.Machine.Caller
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Public PageLog

variable {σ τ : Type} {e : Engine σ} {h : Service σ} {start x y z : σ}
    {id pc i d : Nat} {a : Adapter σ τ} {out : Out}

inductive AfterStatement (e : Engine σ) (x : σ) (id pc i n : Nat) :
    StepResult σ TerminalOut → Prop where
  | failed {k} : AfterStatement e x id pc i n (.fault k)
  | advanced {s : σ} : e.depth s = e.depth x → Position e id pc (i+1) n s →
    AfterStatement e x id pc i n (.step s)

structure Statements (e : Engine σ) : Prop where
  found : ∀ id pc x, Here e id pc 0 x →
    (∃ n, Position e id pc 0 n x) ∨ e.tick x = .fault .unsupported
  motion : ∀ id pc i n x, Position e id pc i n x → i < n →
    AfterStatement e x id pc i n (e.tick x)

-- The program and block did not change, so the successor still
-- decodes the same statement list, including its length.
theorem shifted {n : Nat} {f g : FrameState}
    (p : Position e id pc i n x) (before : e.active x = some f)
    (after : e.active y = some g) (m : Shift f g) :
    Position e id pc (i + 1) n y := by
  obtain ⟨⟨f', act, flag, body, block, idx⟩, f'', b, bb, eq, raw, bbAt, len⟩ := p
  cases Option.some.inj (before.symm.trans act)
  cases Option.some.inj (before.symm.trans eq)
  have moved : activeFrameBody e.program g = some b := by
    unfold activeFrameBody at raw ⊢
    rw [m.source, m.id]
    exact raw
  exact ⟨⟨g, after, m.source.trans flag, m.id.trans body, m.block.trans block,
    m.index.trans (congrArg Nat.succ idx)⟩, g, b, bb, after, moved, bbAt, len⟩

theorem statementAt {n} (rules : Statements e) (pos : Position e id pc i n x)
    (lt : i < n) : Moves e h x fun y => e.tick x = .step y ∧
      e.depth y = e.depth x ∧ Position e id pc (i+1) n y := by
  have shifted := rules.motion _ _ _ _ _ pos lt
  constructor
  · intro o last
    rw [last] at shifted
    cases shifted
  · intro y edge
    cases edge with
    | tick yes =>
      rw [yes] at shifted
      cases shifted with
      | advanced d here => exact ⟨yes, d, here⟩
    | external call _ =>
      obtain ⟨f, b, bb, _, _, _, active, _, body, atBlock, endAt, _⟩ := call
      obtain ⟨⟨_, fr, _, _, block, index⟩, _, _, _, other, raw, atPC, len⟩ := pos
      cases Option.some.inj (active.symm.trans fr)
      cases Option.some.inj (active.symm.trans other)
      cases Option.some.inj (body.symm.trans raw)
      rw [block] at atBlock
      cases Option.some.inj (atBlock.symm.trans atPC)
      rw [← index, endAt, len] at lt
      exact False.elim (Nat.lt_irrefl _ lt)

theorem haveBlock (rules : Statements e)
    (move : (∀ o, e.tick x ≠ .done (.returned o)) → ∃ y, Next e h x y)
    (here : Here e id pc 0 x) : ∃ n, Position e id pc 0 n x := by
  cases rules.found _ _ _ here with
  | inl yes => exact yes
  | inr fault =>
    obtain ⟨y, edge⟩ := move (by intro o done; rw [fault] at done; cases done)
    cases edge with
    | tick go => rw [fault] at go; cases go
    | external call _ =>
      obtain ⟨f, b, bb, _, _, _, active, _, body, block, _⟩ := call
      have witness := here
      obtain ⟨_, frame, _, _, loc, _⟩ := witness
      cases Option.some.inj (active.symm.trans frame)
      rw [loc] at block
      exact ⟨_, here, f, b, bb, active, body, block, rfl⟩

end Update.Machine.Caller
