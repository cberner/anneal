-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ObservedCallSpec
import PublicRun
import FrameDelete

namespace Update.Call
open Spec Dispatch TreeFlow Public

variable {m : Method} {l : Layer} {ret endCell old : Data}
  {ps : List Frame.Code} {reply : Data}

-- For a nonempty stack, fix only the service inputs and bookkeeping.
-- Recover the actual reply regardless of the branch choices reported.
theorem answer (runs : Frame.Answers ps reply) :
    Enabled (fun p : Data × List Data => Frame.Reports ps (p.1 :: p.2))
      (fun p => p.1 = reply) := by
  obtain ⟨⟨ys, ok⟩, all⟩ := runs
  constructor
  · cases ys with
    | nil => cases all [] ok
    | cons v vs => exact ⟨(v, vs), ok⟩
  · intro p done
    exact Option.some.inj (all _ done)

theorem replies {b hit c key g t} (calls : Frame.CutCalls b hit c key g t ps)
    (runs : Frame.Answers ps reply) :
    Enabled (fun p : Data × List Data =>
        Frame.forwarded b hit c key g t (p.1 :: p.2))
      (fun p => p.1 = reply) := by
  obtain ⟨⟨p, ran⟩, unique⟩ := answer runs
  exact ⟨⟨p, (Frame.connected calls _).mp ran⟩,
    fun q feed => unique q ((Frame.connected calls _).mpr feed)⟩

private theorem layer {v es}
    (ok : Checked l.body ⟨m.fixed, m.config, l.target, ret, endCell⟩
      l.owner m.before m.args es v) :
    l.run m ret endCell ⟨es, v, some l.owner, some endCell⟩ ∧
    ∀ r, l.run m ret endCell r → r.value = v ∧ r.owner = some l.owner ∧
      r.cell = some endCell := by
  refine ⟨ok.1, ?_⟩
  intro r ran
  exact (ok.2 _ _ _ _ ran).2

def Inputs (ps : Option (List Data → Prop)) (p : Data × List Data) :=
  match ps with
  | some stack => stack (p.1 :: p.2)
  | none => p.1 = unit ∧ p.2 = []

theorem plain : Enabled (Inputs none) (fun p => p.1 = unit) :=
  ⟨⟨(unit, []), rfl, rfl⟩, fun _ ok => ok.1⟩

theorem through {b init publish ds inner outer} {stack : Option (List Data → Prop)}
    {calls : Data → List Event}
    (got : Enabled (Inputs stack) (fun p => p.1 = reply))
    (seen : Direct.Observed (!m.fixed) m.config b init publish
      (calls reply) ds ret endCell)
    (first : Checked m.inner.body ⟨m.fixed, m.config, m.inner.target, ret, endCell⟩
      m.inner.owner m.before m.args inner ret)
    (last : Checked m.outer.body ⟨m.fixed, m.config, m.outer.target, ret, endCell⟩
      m.outer.owner m.before m.args outer (success old)) :
    Enabled (m.run b init stack calls publish)
      (fun x => m.returns x reply ret old endCell) := by
  obtain ⟨⟨⟨y, ys⟩, progress⟩, all⟩ := got
  obtain ⟨⟨o, ran, accepts⟩, observe⟩ := seen
  obtain ⟨left, forward⟩ := layer (l := m.inner) (m := m) first
  obtain ⟨right, finish⟩ := layer (l := m.outer) (m := m) last
  constructor
  · have head := all (y, ys) progress
    change y = reply at head
    subst y
    obtain ⟨_, _, value, root⟩ := observe o ran accepts
    refine ⟨⟨reply, ys, o,
      ⟨inner, ret, some m.inner.owner, some endCell⟩,
      ⟨outer, success old, some m.outer.owner, some endCell⟩⟩,
      progress, ran, accepts, ?_, endCell, rfl, right⟩
    change m.inner.run m o.result o.root _
    rw [value, root]
    exact left
  · intro x actual
    obtain ⟨stackRun, reached, supplied, up, cell, eq, done⟩ := actual
    have head : x.reply = reply := all (x.reply, x.children) stackRun
    rw [head] at supplied
    obtain ⟨_, _, value, root⟩ := observe _ reached supplied
    rw [value, root] at up
    obtain ⟨same, owner, written⟩ := forward _ up
    have copied := Option.some.inj (eq.symm.trans written)
    rw [same, copied] at done
    obtain ⟨result, caller, finalCell⟩ := finish _ done
    exact ⟨head, value, root, same, written, owner, caller, finalCell, result⟩

end Update.Call
