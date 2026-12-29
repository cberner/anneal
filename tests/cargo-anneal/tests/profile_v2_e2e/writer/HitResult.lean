-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TracePaid
import HitFinish

namespace Hit.Deferred
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Update Update.Machine
open Direct.Example (backend Cache)
open Update.Descent PlanDelete
open WriterPage (page)

noncomputable def invocation : Table.Invocation State Cache :=
  ⟨engine, resume, input, adapter held, resolve⟩

def Kept := Finisher.Replayed source true c (subtree page) 2 sample []

theorem invoke {out : Out}
    (law : Table.Recursive true c compareWords pick Direct.Calls.insertWord
      body backend TableExample.start supply key none schedule)
    (present : lookup key tree.rows ≠ none)
    (call : Measured) (time : Recorded) (slot : Checked)
    (run : Caller.invoke engine resume input 3600 = some out) :
    Kept ∧ Table.Result true c compareWords backend TableExample.start key none
      schedule invocation out ∧
    Versioned.Returned backend c schedule (history held)
      ((adapter held).held out.callerMem) ∧
    Versioned.Counted engine resume input out task.t.visible 0 ∧
    Caller.ReturnSlot.AtReturn 11 engine reader resume input out := by
  obtain ⟨ready, _, result⟩ := Finisher.invoke (i := invocation) (out := out) (reader := reader)
    (t := tree) (h := history held) (pos := task.t.visible)
    (job := job) (cuts := .leaf) (g := root) (d := descent)
    law (fun _ link => (interpreted link).1) rfl present
    (submit _ rfl) .ordinary (observed call time slot) run
  refine ⟨?_, result⟩
  have event : Driver.finish c (subtree page) 2 ∈ schedule.events :=
    .tail _ (.tail _ (.head _))
  exact Finisher.replayed (src := source) (r := sample) ready event rfl rfl rfl

-- Change only the position at a completed call. The private image
-- is identical at every index in this history. The two terminal
-- counts must still be distinguished on the very same execution.
def shifted {σ : Type} (e : Engine σ) (pos : σ → Nat) (x : σ) :=
  match e.tick x with
  | .done (.returned _) => pos x + 1
  | _ => pos x

theorem noExtra {σ : Type} {e : Engine σ} {f : Caller.Handler σ}
    {q : Query} {out : Out} {pos : σ → Nat} {r : σ → Option Out}
    (clock : Versioned.Counted e f q out pos 0)
    (frame : Caller.ReturnSlot.AtReturn 11 e r f q out) :
    (∀ z, (history held).state (shifted e pos z) = (history held).state (pos z)) ∧
    ¬Versioned.Counted e f q out (shifted e pos) 0 := by
  refine ⟨fun _ => rfl, ?_⟩
  intro changed
  obtain ⟨x, z, boot, past, _, _, _, done⟩ := frame
  have eq := (changed x z boot past done).2
  rw [shifted, done, (clock x z boot past done).2] at eq
  cases eq

end Hit.Deferred
