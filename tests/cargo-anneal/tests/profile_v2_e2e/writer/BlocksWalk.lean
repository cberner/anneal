-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BlocksRuleSpec
import FrameUnique

namespace Update.Descent.Blocks
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine

variable {σ τ : Type}

-- Client certificate for the local ABI. The inputs select
-- the service responses. The native record fixes the PCs.
inductive Walk (b : Body) (slot : Option Data) (exit : Option Nat) :
    List Nat → Nat → Regs → List Frame.Input → Prop where
  | done {pc s bb t v} : b.basicBlocks[pc]? = some bb →
    bb.terminator = .return_ → statements s bb.statements = some t →
    t 0 = some v → slot = some v → exit = some pc →
    Walk b slot exit [pc] pc s []
  | more {pc rest s inputs} {a : Frame.Action} {q : Frame.Next} :
    Frame.next b pc s a = some q → q.guard →
    Walk b slot exit rest q.pc q.regs inputs →
    Walk b slot exit (pc :: rest) pc s (a.reply.toList ++ inputs)

variable {b : Body} {slot : Option Data} {exit : Option Nat}
    {pc : Nat} {s : Regs}
  {inputs : List Frame.Input} {rest : List Nat}

private theorem chosen {a : Frame.Action} {q : Frame.Next}
    (route : Walk b slot exit (pc :: rest) pc s (a.reply.toList ++ inputs))
    (more : Frame.next b pc s a = some q) (ok : q.guard) :
    Walk b slot exit rest q.pc q.regs inputs := by
  generalize words : a.reply.toList ++ inputs = todo at route
  cases route with
  | @done _ _ _ t v block ending statement value =>
    apply False.elim
    refine Frame.stopped (x := v) (t := t) ?_ more ok
    rw [step, block]
    dsimp only [bind, Option.bind]
    rw [statement, ending]
    change (t 0).bind (fun w => some (t, Exit.done w)) = _
    rw [value]
    rfl
  | more step yes tail =>
    obtain ⟨rfl, rfl⟩ := Frame.action more ok step yes words
    exact tail

theorem Walk.checked {p : Frame.Code} {x : Sample}
    (h : Walk p.body x.slot x.exit x.visits
      p.start.pc p.start.regs p.start.inputs) :
    Local p x := by
  intro visits i r todo before
  have current : Walk p.body x.slot x.exit visits i r todo := by
    induction before with
    | first => exact h
    | more _ step yes ih => exact chosen ih step yes
  cases current with
  | done block ending result value eq ret =>
    refine ⟨_, rfl, fun _ => ⟨rfl, ret, _, block, ending, ?_⟩⟩
    intro u same
    cases Option.some.inj (result.symm.trans same)
    exact eq.trans value.symm
  | more step yes =>
    refine ⟨_, rfl, ?_⟩
    rintro ⟨_, _, done⟩
    exact False.elim (Frame.stopped done step yes)

theorem Walk.call {id args v dst j t}
    (seen : step b pc s = some (t, .invoke id args dst j))
    (next : Walk b slot exit rest j (put t dst (some v)) inputs) :
    Walk b slot exit (pc :: rest) pc s (.event (.call id args v) :: inputs) := by
  refine .more (a := .supply (.event (.call id args v))) (q :=
    ⟨j, put t dst (some v), id = id ∧ Frame.Supplied args args⟩)
      ?_ ⟨rfl, Or.inl rfl⟩ next
  rw [Frame.next, seen]
  rfl

theorem Walk.jump {j t} (seen : step b pc s = some (t, .jump j))
    (next : Walk b slot exit rest j t inputs) :
    Walk b slot exit (pc :: rest) pc s inputs := by
  refine .more (a := .advance) (q := ⟨j, t, True⟩) ?_ trivial next
  rw [Frame.next, seen]
  rfl

theorem Walk.check {j t cond}
    (seen : step b pc s = some (t, .assert_ cond j)) (h : cond)
    (next : Walk b slot exit rest j t inputs) :
    Walk b slot exit (pc :: rest) pc s inputs := by
  refine .more (a := .advance) (q := ⟨j, t, cond⟩) ?_ h next
  rw [Frame.next, seen]
  rfl

end Update.Descent.Blocks
