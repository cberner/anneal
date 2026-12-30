-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SlotChoiceClient
import SlotExecution
import TypedPathProof
import SlotProof
import NativeWitness

namespace MVCC.SlotChoice
open ControllerPath MirEvidenceTxReadMir TypedCalls
open Slots (Flags bit)

theorem source {s : Flags} {e f} (ok : holds s e f) (slot : f 0 = some (.slot (bitAt s))) :
    e 0 = origin s := by
  have seen := ok 0
  rw [slot] at seen
  rcases s with ⟨a, b, c⟩
  cases a <;> cases b <;>
    rcases seen with ⟨eq, index⟩ | ⟨eq, index⟩ <;> first | exact eq | cases index

theorem law : Law := by
  intro s
  obtain ⟨f, run, answer⟩ := readBack s
  let x := invocation s (route s.pending) f
  have admitted : TypedPath.Admitted body_latestSlot x := ⟨model s, initial s, run⟩
  obtain ⟨⟨first, started⟩, later, one⟩ :=
    TypedPath.law _ _ _ Links.law.allTxReadMir.link_latestSlot _ x admitted
  have ds : decisions x.blocks = [bit s.pending] := choices s.pending
  constructor
  · exact ⟨first, started.used.1, started.used.2.trans ds⟩
  · intro t used
    refine ⟨⟨_, _, admitted⟩, ?_⟩
    intro vs last raw
    have eq : vs = route s.pending ∧ last = f := one (single s) _ _ raw
    obtain ⟨rfl, rfl⟩ := eq
    have checked := later t ⟨used.1, used.2.trans ds.symm⟩
    exact ⟨checked, answer, source checked.raw.result answer, (selectors.2.2.2.2 s).1⟩

end MVCC.SlotChoice
