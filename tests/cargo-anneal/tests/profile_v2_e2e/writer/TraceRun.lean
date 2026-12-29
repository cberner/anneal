-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TraceCollect

namespace Update.Descent.Client
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Direct.Primitive (Returns)

variable {σ τ : Type}
open EditCheck Public Machine.Caller
variable {w : EditCheck.Worker σ} {m : Call.Method} {init : Regs}
    {k : Bytes} {d : Subcall} {a : Adapter σ τ} {r : Sample}

theorem executed {b : Body} {s : Frame.Start} {v : Data}
    (h : s.serves b v) : Frame.Executes ⟨b, s⟩ v := by
  obtain ⟨acts, inputs, ran⟩ := h
  exact ⟨acts, inputs, (ran _).mpr rfl⟩

theorem onlyChild {p : Frame.Code} {v : Data}
    (h : Frame.Answers [p] v) : Frame.Executes p v := by
  obtain ⟨⟨xs, ran⟩, all⟩ := h
  cases xs with
  | nil => cases ran
  | cons x xs =>
    have head := Option.some.inj (all _ ran)
    cases head
    exact ran.1

noncomputable def localView (w : EditCheck.Worker σ) (m : Call.Method)
    (a : Adapter σ τ) :=
  Memory.view w.t.e w.t.id m.config m.fixed
    { a with service := Caller.serve w.t.e w.t.f } w.t.pages w.t.q w.q.requests

noncomputable def locate (w : EditCheck.Worker σ) (m : Call.Method)
    (init : Regs) (root : Bool := false) : Option (σ × Nat) :=
  match w.t.e.boot w.t.q with
  | .error _ => none
  | .ok x =>
    match CallPause.locate w m w.t.id m.outer 24 0
        (frame m.outer.owner m.before m.args) x with
    | none => none
    | some inner =>
      match CallPause.locate w m m.outer.target m.inner 24 0
          (frame m.inner.owner m.before m.args) inner with
      | none => none
      | some y =>
        CallPause.seek w (stop root) (note root) w.fuel
          ⟨0, init, w.q.events, w.q.drops, y⟩

-- This identifies the entry and destination independently of the
-- particular return or publication condition used by a client.
theorem locatedAt {start x : σ} {receiver : Nat} {root : Bool}
    (service : a.service = EditCheck.serve w.t.e w.t.f)
    (whereAt : locate w m init root = some (start, receiver))
    (boot : w.t.e.boot w.t.q = .ok x) :
    ∀ y, CalledFrom w.t.e a m.outer.target m m.inner
      (CalledFrom w.t.e a w.t.id m m.outer (fun z => z = x)) y →
      At root w start receiver ⟨0, init, w.q.events, w.q.drops, y⟩ := by
  intro y entered
  unfold locate at whereAt
  rw [boot] at whereAt
  dsimp only at whereAt
  generalize outer : CallPause.locate _ _ _ _ _ _ _ _ = stage at whereAt
  cases stage with
  | none => cases whereAt
  | some middle =>
    dsimp only at whereAt
    generalize second : CallPause.locate _ _ _ _ _ _ _ _ = body at whereAt
    cases body with
    | none => cases whereAt
    | some z =>
      have eq : y = z := by
        apply reachedChild (w := w) service _ entered
        intro u seen
        have first : u = middle := by
          apply reachedChild (w := w) service _ seen
          intro v hv
          cases hv
          exact ⟨_, outer⟩
        cases first
        exact ⟨_, second⟩
      cases eq
      exact Or.inr ⟨w.fuel, whereAt⟩

theorem auditedAt {start : σ} {receiver : Nat}
    (code : m.inner.target = w.id) (width : m.fixed = w.t.fixed)
    (conf : m.config = w.t.c)
    (whereAt : locate w m init = some (start, receiver))
    (trace : ∃ y path, w.t.trail (w.t.e.depth start) w.fuel start = some (y, path) ∧
      Charges.Observed w.t.fixed w.t.c k w.t.e (localView w m a) d path receiver y) :
    Audit k d w.t.e w.t.id m w.b init w.q a w.t.pages w.t.f w.t.q := by
  intro x boot adapter inner work
  rw [width, conf, code]
  refine covers (w := w) rfl ?_ trace
  exact locatedAt rfl whereAt boot

noncomputable def inspect (w : EditCheck.Worker σ) (m : Call.Method) (init : Regs)
    (a : Adapter σ τ) : Option Sample := do
  let (x, receiver) ← locate w m init
  let (y, path) ← w.t.trail (w.t.e.depth x) w.fuel x
  let view := localView w m a
  some ⟨(path.filterMap (capture w.t.fixed w.t.e view.abi)).reverse,
    view.abi.reg y receiver, (Charges.groups w.t.fixed w.t.e view path).reverse⟩

theorem audited (code : m.inner.target = w.id) (width : m.fixed = w.t.fixed)
    (conf : m.config = w.t.c)
    (read : inspect w m init a = some r)
    (good : Sample.Valid w.t.fixed w.t.c k d r) :
    Audit k d w.t.e w.t.id m w.b init w.q a w.t.pages w.t.f w.t.q := by
  unfold inspect at read
  cases found : locate w m init with
  | none => rw [found] at read; cases read
  | some p =>
    obtain ⟨x, receiver⟩ := p
    refine auditedAt code width conf found ?_
    simp only [found, Option.bind_eq_bind, Option.bind_some] at read
    cases ran : w.t.trail (w.t.e.depth x) w.fuel x with
    | none => rw [ran] at read; cases read
    | some result =>
      obtain ⟨y, path⟩ := result
      rw [ran] at read
      cases read
      exact ⟨_, _, rfl, good⟩

end Update.Descent.Client
