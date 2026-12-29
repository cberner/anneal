-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TraceEntry
import CallResume

namespace Update.Descent.Client
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Direct.Primitive (Returns)

variable {σ τ : Type}
open EditCheck EditCheck.Witness

abbrev Row := List (Nat × Option Data)

structure Sample where
  returns : Row
  received : Option Data
  windows : List (List Request)

def Sample.Valid (fixed : Bool) (c : Config) (k : Bytes) (d : Subcall) (s : Sample) :=
  ∃ ys bills, Slots fixed d s.returns ys ∧ s.received = ys.head? ∧
    s.windows = [] :: bills ∧ Charges.Each fixed c k ys bills d

-- A nonempty deletion can have both a recursive call and a root
-- operation. Stop at the selected one and check it is unique even
-- when the other call also appears in the trace.
def stop : Bool → Direct.Transfer → Bool
  | false => CallPause.recursive
  | true => fun op => match op with
    | .finish .. => true
    | _ => false

def matching : Bool → Event → Option (Nat × Data)
  | false => selected
  | true => fun ev => match ev with
    | .call id _ v => if id == Site.finish then some (id, v) else none
    | _ => none

def note (root : Bool) (_ : Nat) (p : AtBlock σ) (z : σ) (_ : Regs)
    (op : Direct.Transfer) : Option (σ × Nat) :=
  match op with
  | .call _ _ dst _ | .finish _ dst _ =>
    if (p.events.tail.filterMap (matching root)).isEmpty then some (z, dst) else none
  | _ => none

variable {w : EditCheck.Worker σ} {start : σ} {slot : Nat}
    {pc j : Nat} {s t u : Regs} {es tail : List Event} {ds rest : List Data}
    {op : Direct.Transfer} {x z y : σ} {path : List (σ × σ)}

variable {root : Bool}

def At (root : Bool) (w : EditCheck.Worker σ) (start : σ) (slot : Nat) (p : AtBlock σ) :=
  p.events.filterMap (matching root) = [] ∨
    ∃ n, CallPause.seek w (stop root) (note root) n p = some (start, slot)

private theorem empty {v : Event} (h : (v :: es).filterMap (matching root) = []) :
    matching root v = none ∧ es.filterMap (matching root) = [] := by
  rw [List.filterMap_cons] at h
  cases one : matching root v with
  | none => rw [one] at h; exact ⟨rfl, h⟩
  | some => rw [one] at h; cases h

def AtCall (root : Bool) (start : σ) (slot : Nat) (z : σ) (op : Direct.Transfer) :=
  match op with
  | .call _ _ dst _ | .finish _ dst _ =>
    stop root op = true → z = start ∧ dst = slot
  | _ => True

theorem skip
    (atStep : At root w start slot ⟨pc, s, es, ds, x⟩)
    (act : Direct.step w.b.code pc s = some (t, op))
    (take : Take w.t.c w.q.effect t op es ds j u tail rest)
    (pre : Lead w.t.e w.id pc 0 x z)
    (moves : Segment w.t.e w.t.view.service (w.t.e.depth z) z y path) :
    At root w start slot ⟨j, u, tail, rest, y⟩ ∧ AtCall root start slot z op := by
  rcases atStep with silent | ⟨n, got⟩
  · cases take with
    | jump | check | drop => exact ⟨Or.inl silent, trivial⟩
    | finish =>
      obtain ⟨no, noneLeft⟩ := empty silent
      refine ⟨Or.inl noneLeft, ?_⟩
      intro test
      cases root
      · cases test
      · cases no
    | call =>
      obtain ⟨no, noneLeft⟩ := empty silent
      refine ⟨Or.inl noneLeft, ?_⟩
      intro test
      cases root
      · rw [matching, selected, show recursive _ = true from test] at no
        cases no
      · cases test
  cases n with
  | zero => cases got
  | succ n =>
    rw [CallPause.seek] at got
    dsimp only at got
    rw [act] at got
    generalize before : lead _ _ _ _ _ _ = initial at got
    cases initial with
    | none => cases got
    | some r =>
      cases sameEnd (leading before) pre
      dsimp only at got
      split at got
      · rename_i yes
        cases take with
        | jump | check | drop => cases root <;> cases yes
        | call | finish =>
          rw [note] at got
          split at got
          · rename_i h
            have clear := List.isEmpty_iff.mp h
            cases got
            exact ⟨Or.inl clear, fun _ => ⟨rfl, rfl⟩⟩
          · cases got
      · rename_i no
        generalize call : w.transfer z t es ds op = response at got
        cases response with
        | none => cases got
        | some pair =>
          obtain ⟨b, route⟩ := pair
          obtain ⟨run, info⟩ := EditCheck.Worker.transferOk call
          obtain ⟨rfl, rfl⟩ := samePath EditCheck.one run moves
          obtain ⟨rfl, rfl, rfl, rfl, _⟩ := info _ _ _ _ take
          dsimp only at got
          split at got
          · refine ⟨Or.inr ⟨n, ?_⟩, ?_⟩
            · exact got
            cases op with
            | call | finish => exact fun yes => False.elim (no yes)
            | _ => trivial
          · cases got

theorem currentRow {w : EditCheck.Worker σ} {a : Adapter σ τ}
    {pc : Nat} {s : Regs} {es : List Event} {ds : List Data}
    {init : Regs} {input : σ → Prop} {x : σ}
    (service : a.service = w.t.view.service)
    (entered : ∀ y, input y → At root w start slot ⟨0, init, w.q.events, w.q.drops, y⟩)
    (seen : Publications.Arrived w.t.e a w.t.c w.id w.b init w.q input
      pc s es ds x) :
    At root w start slot ⟨pc, s, es, ds, x⟩ := by
  induction seen with
  | first h => exact entered _ h
  | step _ act take pre path ih =>
    rw [service] at path
    exact (skip ih act take pre path).1

theorem covers {a : Adapter σ τ}
    {init : Regs} {input : σ → Prop}
    {condition : σ → Nat → σ → List (σ × σ) → Prop}
    (service : a.service = w.t.view.service)
    (entered : ∀ y, input y → At false w start slot ⟨0, init, w.q.events, w.q.drops, y⟩)
    (checked : ∃ y path, w.t.trail (w.t.e.depth start) w.fuel start = some (y, path) ∧
      condition start slot y path) :
    OnRecursive w.t.c w.t.e a w.id w.b init w.q input condition := by
  intro pc s f xs v es ds x t dst j z y path reached step test lead segment
  have before := currentRow service entered reached
  rw [service] at segment
  obtain ⟨rfl, rfl⟩ := (skip before step .call lead segment).2 test
  obtain ⟨exit, edges, trail, observed⟩ := checked
  obtain ⟨rfl, rfl⟩ := samePath EditCheck.one (EditCheck.Case.crossed trail) segment
  exact observed

end Update.Descent.Client
