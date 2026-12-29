-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TraceSites
import EditSegment

namespace Update.Descent.Client
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Machine

variable {τ : Type}

def addPosting (a : Adapter State τ) (x y : State) (more : List Posting) :=
  match publication a (x, y) with
  | none => more
  | some event => event :: more

-- Read the stack at every publication between boot and the public
-- return. There is no skip rule for a wrapper or a passive callback.
inductive Through (t : EditCheck.Case State) (a : Adapter State τ) :
    State → Out → List Posting → Prop where
  | done {x out} : t.e.tick x = .done (.returned out) → Through t a x out []
  | step {x y out sites} :
    Next t.e (Caller.serve t.e t.f) x y → Through t a y out sites →
    Through t a x out (addPosting a x y sites)

def CompleteCall (t : EditCheck.Case State) (a : Adapter State τ)
    (sites : List Posting) :=
  ∃ start, t.e.boot t.q = .ok start ∧
    (∃ n out, Caller.invoke t.e t.f t.q n = some out) ∧
    ∀ n out, Caller.invoke t.e t.f t.q n = some out → Through t a start out sites

variable {t : EditCheck.Case State} {a : Adapter State τ} {x y : State} {out : Out}
    {sites rest : List Posting} {d : Nat} {path : List (State × State)}

private theorem successor (n : Nat) (h : Next t.e (Caller.serve t.e t.f) x y) :
    Caller.execute t.e t.f (n+1) x = Caller.execute t.e t.f n y := by
  cases h with
  | tick step => rw [Caller.execute, step]
  | external call served =>
    rw [Caller.execute, served.2]
    simp only [served.1, Caller.accepts call, ite_true]

theorem Through.executes (h : Through t a x out sites) :
    (∃ n, Caller.execute t.e t.f n x = some out) ∧
    ∀ n v, Caller.execute t.e t.f n x = some v → v = out := by
  induction h with
  | done returned =>
    refine ⟨⟨1, ?_⟩, ?_⟩
    · rw [Caller.execute, returned]
    intro n v ok
    cases n with
    | zero => cases ok
    | succ n =>
      rw [Caller.execute, returned] at ok
      exact (Option.some.inj ok).symm
  | step next _ ih =>
    obtain ⟨⟨n, run⟩, every⟩ := ih
    refine ⟨⟨n+1, (successor (t := t) n next).trans run⟩, ?_⟩
    intro m v ok
    cases m with
    | zero => cases ok
    | succ m =>
      rw [successor (t := t) m next] at ok
      exact every _ _ ok

theorem Through.complete (boot : t.e.boot t.q = .ok x)
    (h : Through t a x out sites) : CompleteCall t a sites := by
  obtain ⟨⟨n, run⟩, every⟩ := h.executes
  refine ⟨x, boot, ⟨n, out, ?_⟩, ?_⟩
  · rw [Caller.invoke, boot]
    exact run
  intro i other ok
  rw [Caller.invoke, boot] at ok
  cases every _ _ ok
  exact h

-- Neither a longer fuel budget nor another derivation for the
-- same public input can change a posting or its publishing stack.
theorem Through.unique {v : Out} (p : Through t a x out sites)
    (q : Through t a x v rest) : sites = rest := by
  have one : Determinate t.e (Caller.serve t.e t.f) := Caller.one
  induction p generalizing rest v with
  | done returned =>
    cases q with
    | done => rfl
    | step edge => exact False.elim (one.2 _ _ _ returned edge)
  | step move _ ih =>
    cases q with
    | done last => exact False.elim (one.2 _ _ _ last move)
    | step edge more =>
      cases one.1 _ _ _ move edge
      rw [ih more]

theorem CompleteCall.unique (p : CompleteCall t a sites)
    (q : CompleteCall t a rest) : sites = rest := by
  obtain ⟨x, boot, ⟨n, v, run⟩, first⟩ := p
  obtain ⟨y, same, _, second⟩ := q
  rw [boot] at same
  cases same
  exact (first n v run).unique (second n v run)

private theorem attach (x y : State) (path : List (State × State)) :
    ((x, y) :: path).filterMap (publication a) ++ rest =
      addPosting a x y (path.filterMap (publication a) ++ rest) := by
  rw [List.filterMap_cons]
  unfold addPosting
  cases publication a (x, y) <;> rfl

theorem Through.prepend
    (span : Segment t.e (Caller.serve t.e t.f) d x y path)
    (done : Through t a y out rest) :
    Through t a x out (path.filterMap (publication a) ++ rest) := by
  induction span with
  | stop edge _ =>
    rw [attach, List.filterMap_nil, List.nil_append]
    exact .step edge done
  | more edge _ _ ih =>
    rw [attach]
    exact .step edge (ih done)

end Update.Descent.Client
