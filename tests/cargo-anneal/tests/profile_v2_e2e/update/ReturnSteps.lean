-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReturnWorkerSpec
import ForwardSpan

namespace Update.Machine.Caller
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Public PageLog

variable {σ τ : Type} {e : Engine σ} {h : Service σ} {start x y z : σ}
    {id pc i d : Nat} {a : Adapter σ τ} {out : Out}

-- A paired prefix contains already encountered block entries.
-- Retain enough to identify the branch, active frame and bindings.
def Current (e : Engine σ) (h : Service σ) (start : σ)
    (id pc : Nat) (x : σ) :=
  Past e h start x ∧ 0 < e.depth x ∧ Here e id pc 0 x

theorem Past.follow (pre : Past e h start x) (path : Span e h d x z) :
    Past e h start z := by
  induction path with
  | nil => exact pre
  | cons step _ _ ih => exact ih (.step pre step)

structure Execution (e : Engine σ) (h : Service σ) (start : σ) (out : Out) : Prop where
  shape : Shape e h start
  suffix : ∀ {x}, Past e h start x → Run e h (.done (.returned out)) x

namespace Execution

theorem along (unique : Determinate e h)
    (run : Run e h (.done (.returned out)) start) (p : Past e h start x) :
    Run e h (.done (.returned out)) x := by
  induction p with
  | first => exact run
  | step _ edge ih =>
    cases ih with
    | stop last => exact False.elim (unique.2 _ _ _ last edge)
    | more tick tail =>
      cases unique.1 _ _ _ edge (.tick tick)
      exact tail
    | leaf callee answer tail =>
      cases unique.1 _ _ _ edge (.external callee answer)
      exact tail

theorem run (w : Execution e h start out) :
    Run e h (.done (.returned out)) start :=
  w.suffix .first

theorem next (w : Execution e h start out) (p : Past e h start x)
    {rule : σ → Prop} (moves : Moves e h x rule) :
    ∃ y, Next e h x y ∧ rule y := by
  cases w.suffix p with
  | stop last => exact False.elim (moves.1 _ last)
  | more tick _ => exact ⟨_, .tick tick, moves.2 _ (.tick tick)⟩
  | leaf call reply _ => exact ⟨_, .external call reply, moves.2 _ (.external call reply)⟩

-- In a returning run there is a first step back to every positive
-- caller depth below the active frame. Induct on the raw run, with
-- ordinary and external steps both counting toward the segment.
private theorem deeper (shape : Shape e h start)
    (run : Run e h (.done (.returned out)) x)
    (past : Past e h start x) (pos : 0 < d) (high : d < e.depth x) :
    ∃ y path, Segment e h d x y path := by
  generalize last : (StepResult.done (TerminalOut.returned out) : StepResult σ TerminalOut) = r at run
  induction run with
  | stop done =>
    cases last
    rw [shape.endOfRun _ _ past done] at high
    exact False.elim (Nat.not_lt_of_ge pos high)
  | more tick _ ih =>
    have edge := Next.tick (service := h) tick
    have lo := Nat.le_of_succ_le_succ (Nat.le_trans high (shape.pop _ _ past edge))
    cases Nat.lt_or_eq_of_le lo with
    | inl up =>
      obtain ⟨_, _, tail⟩ := ih (.step past edge) up last
      exact ⟨_, _, .more edge up tail⟩
    | inr level => exact ⟨_, _, .stop edge level.symm⟩
  | leaf call answer _ ih =>
    have edge := Next.external call answer
    have lo := Nat.le_of_succ_le_succ (Nat.le_trans high (shape.pop _ _ past edge))
    cases Nat.lt_or_eq_of_le lo with
    | inl up =>
      obtain ⟨_, _, tail⟩ := ih (.step past edge) up last
      exact ⟨_, _, .more edge up tail⟩
    | inr level => exact ⟨_, _, .stop edge level.symm⟩
  | direct => cases last

theorem segment (w : Execution e h start out) (p : Past e h start x)
    (pos : 0 < e.depth x) (action : Stays e h x) :
    ∃ y path, Segment e h (e.depth x) x y path := by
  obtain ⟨_, edge, lo⟩ := w.next p action
  cases Nat.lt_or_eq_of_le lo with
  | inl up =>
    have entered := p.step edge
    obtain ⟨_, _, tail⟩ := deeper w.shape (w.suffix entered) entered pos up
    exact ⟨_, _, .more edge up tail⟩
  | inr level => exact ⟨_, _, .stop edge level.symm⟩

end Execution

-- To construct a public return, request only the next step and
-- the first return from each helper. The latter needs evidence
-- specific to the call site. The nested mutation is never a helper
-- of its two forwarding wrappers.
structure Guide (e : Engine σ) (h : Service σ) (start : σ)
    (helper : σ → Prop) : Prop where
  shape : Shape e h start
  next : ∀ {x}, Past e h start x → ∀ {rule}, Moves e h x rule →
    ∃ y, Next e h x y ∧ rule y
  segment : ∀ {x}, Past e h start x → 0 < e.depth x → Stays e h x →
    helper x → ∃ y path, Segment e h (e.depth x) x y path

def SideCalls (e : Engine σ) (h : Service σ) (start : σ) (helper : σ → Prop)
    (id : Nat) (l : Call.Layer) :=
  ∀ pc s t name args dst j y z,
    step l.body pc s = some (t, .invoke name args dst j) →
    name ≠ l.target → Lead e id pc 0 y z → Past e h start z → helper z

structure Route (e : Engine σ) (h : Service σ) (start : σ) (id : Nat)
    (m : Call.Method) (helper : σ → Prop) : Prop where
  steps : Guide e h start helper
  outer : SideCalls e h start helper id m.outer
  inner : SideCalls e h start helper m.outer.target m.inner
  worker : ∀ pc y z, Lead e m.inner.target pc 0 y z → Past e h start z → helper z

-- A known successful suffix already pays for every such segment.
-- This direction works even for a restricted service relation.
theorem Execution.route (w : Execution e h start out) (id : Nat) (m : Call.Method) :
    Route e h start id m (fun _ => True) :=
  ⟨⟨w.shape, fun {_} p {_} moves => w.next p moves,
      fun {_} p pos act _ => w.segment p pos act⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ => True.intro,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ => True.intro, fun _ _ _ _ _ => True.intro⟩

namespace Guide

variable {helper : σ → Prop}

private theorem rest (w : Guide e h start helper) {n : Nat}
    (past : Past e h start x) (atPC : Position e id pc i (i+n) x) :
    ∃ z, Lead e id pc i x z := by
  induction n generalizing i x with
  | zero =>
    obtain ⟨here, f, b, bb, active, body, block, len⟩ := atPC
    exact ⟨x, .stop here active body block len⟩
  | succ n ih =>
    have lt : i < i + (n+1) := Nat.succ_le_succ (Nat.le_add_right i n)
    obtain ⟨_, edge, tick, depth, nextPC⟩ :=
      w.next past (w.shape.statement _ _ _ _ _ past atPC lt)
    rw [show i + (n+1) = (i+1)+n from (Nat.succ_add i n).symm] at nextPC
    obtain ⟨z, path⟩ := ih (.step past edge) nextPC
    exact ⟨z, .more atPC.1 tick depth.symm path⟩

theorem leading (w : Guide e h start helper) (cur : Current e h start id pc x) :
    ∃ z, Lead e id pc 0 x z ∧ Past e h start z ∧ 0 < e.depth z := by
  obtain ⟨n, first⟩ := w.shape.block _ _ _ cur.1 cur.2.2
  rw [← Nat.zero_add n] at first
  obtain ⟨z, path⟩ := w.rest cur.1 first
  have pre := path.reach h
  exact ⟨z, path, cur.1.follow pre.1, pre.2.symm ▸ cur.2.1⟩

end Guide
end Update.Machine.Caller
