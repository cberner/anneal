-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MissCheck
import OrderedVerify

namespace Miss
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Update Update.Machine
open WriterPage (page)
open Direct.Example (backend Cache)
open Hit (engine c body held resolve resume tree dir rows supply)

-- At return, every byte in caller memory has its input value.
-- Check the original root checksum as well as the page and length.
def ExampleRun :=
  ∃ x, (Memory.Start engine 11 method body init backend held schedule
      adapter resolve input x ∧
    Caller.Aligned engine 11 method body init backend held schedule
      adapter resolve resume input) ∧
    Caller.Shape engine adapter.service x ∧
    (∃ out, Run engine adapter.service (.done (.returned out)) x) ∧
    ∀ out, Run engine adapter.service (.done (.returned out)) x →
      EmptyEdit.Invoked engine resume input out ∧
      EmptyEdit.Calls engine resume out calls x ∧
      out.ret = EmptyEdit.success ∧ out.callerMem = input.callerMem ∧
      Memory.value resolve (backend.read (adapter.held out.callerMem)) out = some none ∧
      Memory.owed resolve out = some none ∧
      Memory.root engine.program 11 input out.callerMem = some (some ⟨page, 5, 3⟩) ∧
      Memory.buffer out.callerMem (EmptyEdit.ptr 14) 64 = some Hit.image ∧
      adapter.held out.callerMem = held ∧
      Direct.Example.Pages.Contains true (backend.read (adapter.held out.callerMem))
        page rows

private theorem same {q : Schedule} (empty : q.requests = [])
    (straight : q.Straight schedule.events []) :
    q = schedule := by
  obtain ⟨events, drops, finish, effect⟩ := straight
  obtain ⟨sub, top⟩ := List.append_eq_nil_iff.mp empty
  exact Schedule.eq_of_fields events drops finish effect sub top

private theorem applyLaw
    (law : Machine.Miss true c compareWords body (Output true c compareWords)) :
    ExampleRun := by
  obtain ⟨seek, q, ret, _, empty, straight, ⟨⟨_, _, back, _⟩, launch, _⟩, _⟩ :=
    law Cache backend held dir (Direct.Example.Pages.validBackend true)
      (fun _ => rfl) 0 tree supply key 5 Hit.starts (fun _ => rfl) rfl
  have pos : seek = .stop page Hit.image rows 3 page false :=
    (ret (fun s => s = .stop page Hit.image rows 3 page false)).mp
      ⟨⟨rfl, Nat.le_refl 3⟩, rfl⟩
  cases pos
  cases same empty straight
  obtain ⟨x, witness⟩ := ready checked
  obtain ⟨progress, shape, all⟩ :=
    EmptyEdit.invoke resume launch witness rfl back (congrArg Option.isSome sequence)
  refine ⟨x, witness, shape, progress, ?_⟩
  intro out raw
  obtain ⟨ran, _, ⟨unchanged, old, header, map⟩, value, root, release⟩ := all out raw
  obtain ⟨trace, eq⟩ := EmptyEdit.recordedOut sequence witness.1.1 raw
  subst out
  exact ⟨ran, trace, rfl, rfl, value _ old, release.1 old,
    (root (some ⟨page, 5, 3⟩) header).1, rfl, unchanged,
    Direct.Example.Pages.contains (w := true) map rfl⟩

theorem exercise : ExampleRun := by
  obtain ⟨_, _, _, _, _, _, _, updates, _⟩ := Ordered.verify
  obtain ⟨_, _, _, _, _, words, _⟩ := updates
  exact applyLaw (words Hit.base).2.2.1

end Miss
