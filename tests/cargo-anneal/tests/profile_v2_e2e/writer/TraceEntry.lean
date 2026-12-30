-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TraceClient
import CallBoundary
import EditProof

namespace Update.Descent.Client
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Direct.Primitive (Returns)

variable {σ τ : Type}
open EditCheck EditCheck.Witness Public Machine.Caller
variable {w : EditCheck.Worker σ} {a : Adapter σ τ} {id pc : Nat} {m : Call.Method}
    {l : Call.Layer} {s : Regs} {input : σ → Prop}
    {x y dest : σ} {due : Bool}

def StopsAt (w : EditCheck.Worker σ) (id : Nat) (m : Call.Method)
    (l : Call.Layer) (pc : Nat) (s : Regs) (x dest : σ) :=
  ∃ n, CallPause.locate w m id l n pc s x = some dest

private theorem through (service : a.service = EditCheck.serve w.t.e w.t.f)
    (begin : ∀ x, input x →
      StopsAt w id m l 0 (frame l.owner m.before m.args) x dest)
    (p : Seen w.t.e a id m l input pc s due x) (active : due = true) :
    StopsAt w id m l pc s x dest := by
  induction p with
  | first h => exact begin _ h
  | jump _ step pre tick ih =>
    obtain ⟨n, next⟩ := ih active
    cases n with
    | zero => cases next
    | succ n =>
      rw [CallPause.locate, step] at next
      generalize eq : lead _ _ _ _ _ _ = r at next
      cases r with
      | none => cases next
      | some z =>
        cases sameEnd (leading eq) pre
        dsimp only at next
        unfold EditCheck.advance at next
        rw [tick] at next
        exact ⟨n, next⟩
  | other _ step other calls pre segment ih =>
    obtain ⟨n, next⟩ := ih active
    cases n with
    | zero => cases next
    | succ n =>
      rw [CallPause.locate, step] at next
      generalize eq : lead _ _ _ _ _ _ = r at next
      cases r with
      | none => cases next
      | some z =>
        cases sameEnd (leading eq) pre
        dsimp only at next
        rw [ite_eq_right (fun h => other (Nat.beq_eq.mp h)), calls] at next
        generalize h : Case.trail _ _ _ _ = result at next
        cases result with
        | none => cases next
        | some pair =>
          obtain ⟨endAt, edges⟩ := pair
          have path := Case.crossed h
          rw [service] at segment
          cases (samePath EditCheck.one path segment).1
          exact ⟨n, next⟩
  | back => cases active

theorem reachedChild (service : a.service = EditCheck.serve w.t.e w.t.f)
    (begin : ∀ x, input x →
      StopsAt w id m l 0 (frame l.owner m.before m.args) x dest)
    (p : CalledFrom w.t.e a id m l input y) : y = dest := by
  obtain ⟨_, _, _, _, _, _, _, _, seen, step, pre, tick⟩ := p
  obtain ⟨n, next⟩ := through service begin seen rfl
  cases n with
  | zero => cases next
  | succ n =>
    rw [CallPause.locate, step] at next
    generalize eq : lead _ _ _ _ _ _ = r at next
    cases r with
    | none => cases next
    | some z =>
      cases sameEnd (leading eq) pre
      simp only [Nat.beq_refl, ite_true] at next
      rw [advanced next] at tick
      cases tick
      rfl

end Update.Descent.Client
