-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import VersionedClient

namespace Update.Descent.Versioned.Slot
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Public Machine.Caller
open Machine.Payment (History)
open EditCheck

variable {σ τ : Type} {w : EditCheck.Worker σ} {t : Case σ}
    {m : Call.Method} {init : Regs} {x z : σ} {reader : σ → Option Out}
    {db : Direct.Backend τ} {h : History τ} {k : Bytes} {d : Subcall}

-- Stop just before the outer return. Read the raw slot with its
-- installed reader, decode the guard and root in the surviving memory,
-- and compare both with the block result. Keep the publication
-- reader separate so its agreement can be tested independently.
noncomputable def inspect (t : Case σ) (reader : σ → Option Out)
    (saved : CallerMemory → Nat) (x z : σ) (v root : Data) :=
  match reader z with
  | none => none
  | some out =>
    if returnedAt t.e t.id z && !(Memory.first t.e t.id z) &&
        Nat.beq (t.visible z) (t.visible x) &&
        Nat.beq (saved out.callerMem) (t.visible x) &&
        matchesData (t.view.abi.returned out) v &&
        matchesData (t.view.abi.header out.callerMem) root then
      some (Reply.mk z v root)
    else none

noncomputable def visit (w : EditCheck.Worker σ) (m : Call.Method)
    (init : Regs) (reader : σ → Option Out) (saved : CallerMemory → Nat) :=
  let child := w.stage m m.outer.target m.inner fun x =>
    if Nat.beq (w.t.visible x) 0 then
      w.walk w.fuel ⟨0, init, w.q.events, w.q.drops, x⟩
    else none
  wrapTo w.t w.t.id (inspect w.t reader saved) m m.outer child 24 0
    (frame m.outer.owner m.before m.args) true

noncomputable def check (w : EditCheck.Worker σ) (m : Call.Method)
    (init : Regs) (reader : σ → Option Out) (saved : CallerMemory → Nat := w.t.saved) :=
  match w.t.e.boot w.t.q, Memory.inputs w.t.q m.fixed with
  | .ok x, some vs =>
    compare vs m.args && matchesData
      ((Memory.root w.t.e.program w.t.id w.t.q w.t.q.callerMem).map Memory.encode)
      m.before && Nat.beq (w.t.posted x) 0 && (visit w m init reader saved x).isSome
  | _, _ => false

def Reads (t : Case σ) (reader : σ → Option Out) (x z : σ) (u : Regs) (v : Data) :=
  Memory.first t.e t.id z = false ∧ t.visible z = t.visible x ∧
  ∀ out, reader z = some out →
    t.saved out.callerMem = t.visible x ∧ t.view.abi.returned out = some v ∧
    t.view.abi.header out.callerMem = read u slot

-- Keep the prefix ending at a successful raw read. The reader
-- itself need not certify that the machine can take another step.
def Reached (t : Case σ) (reader : σ → Option Out) (x : σ) :=
  ∃ z out, Span t.e t.view.service (t.e.depth x) x z ∧
    t.e.depth z = t.e.depth x ∧ ReturnsAt t.e t.id z ∧ reader z = some out

private theorem earlier : Carries t (Reached t reader) := by
  intro x y found path depth
  obtain ⟨z, out, rest, level, last, readAt⟩ := found
  rw [depth] at rest
  exact ⟨z, out, path.join rest, level.trans depth, last, readAt⟩

theorem inspected {u v root r}
    (cell : read u slot = some root)
    (ok : inspect t reader t.saved x z v root = some r) :
    Reached t reader z ∧ ReturnsAt t.e t.id z ∧ Reads t reader x z u v := by
  unfold inspect at ok
  split at ok
  · cases ok
  · rename_i out raw
    split at ok
    · rename_i valid
      simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at valid
      obtain ⟨⟨⟨⟨⟨ret, later⟩, quiet⟩, same⟩, value⟩, rootVal⟩ := valid
      refine ⟨⟨z, out, .nil, rfl, returned ret, raw⟩, returned ret, later, quiet, ?_⟩
      intro other eq
      cases Option.some.inj (raw.symm.trans eq)
      exact ⟨same, matched value, (matched rootVal).trans cell.symm⟩
    · cases ok

-- Only the child's return needs the adapter exit rule, since the
-- caller must resume. The outermost path ends with the raw read.
theorem checked {r} (target : m.inner.target = w.id)
    (ok : visit w m init reader w.t.saved x = some r) :
    let inner := LayerPath w.t m.outer.target m m.inner (Initial w init)
    Reached w.t reader x ∧
      beginAt m m.outer (PathWith w.t w.t.id m m.outer (beginAt m m.inner inner)
      (Reads w.t reader)) x := by
  refine wrappedTo (goal := Reached w.t reader) earlier
    (accept := inspect w.t reader w.t.saved) (reads := Reads w.t reader)
    (fun _ _ _ _ _ => inspected) ?_ ok
  intro y a child
  apply wrapped _ child
  intro z b worker
  split at worker
  · rename_i before
    obtain ⟨exit, run⟩ := EditCheck.Worker.walked worker
    rw [target]
    exact ⟨exit, Nat.beq_eq.mp before, run⟩
  · cases worker

end Update.Descent.Versioned.Slot
