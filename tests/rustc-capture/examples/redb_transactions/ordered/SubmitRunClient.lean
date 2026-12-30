-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SubmitRun

namespace MVCC.SubmitRun.Client
open TypedCalls TagRun

theorem entered (failed) : (outer failed).passes ∧ (checked failed).passes ∧
    (latched failed).passes ∧ (release failed).passes := by
  cases failed <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem latchActions : armed.passes ∧ disarm.passes ∧ invalidate.passes := ⟨rfl, rfl, rfl⟩

theorem directory (q restore mode record worker) :
    (helper q restore ⟨mode, true, record, worker⟩).passes := by
  cases mode <;> cases record <;> cases worker <;> cases q <;> cases restore <;> rfl

theorem record (q restore worker) :
    (helper q restore ⟨.immediate, false, true, worker⟩).passes := by
  cases q <;> cases restore <;> cases worker <;> rfl

theorem deferred (q restore record worker) :
    (helper q restore ⟨.deferred, false, record, worker⟩).passes := by
  cases q <;> cases restore <;> cases record <;> cases worker <;> rfl

theorem immediate (q restore worker) :
    (helper q restore ⟨.immediate, false, false, worker⟩).passes := by
  cases q <;> cases restore <;> cases worker <;> rfl

theorem dispatch (q restore r) : (helper q restore r).passes := by
  obtain ⟨mode, first, second, last⟩ := r
  cases first with
  | true => exact directory _ _ _ _ _
  | false =>
    cases mode with
    | deferred => exact deferred _ _ _ _
    | immediate =>
      cases second
      · exact immediate _ _ _
      · exact record _ _ _

-- A record error drops the still-owned user root. A successful
-- record followed by a worker error has already moved it.
example (q t) : (helper q t ⟨.immediate, false, true, false⟩).expected.drops =
    [28, 47, 20] := rfl

example (q t) : (helper q t ⟨.immediate, false, false, true⟩).expected.drops =
    [28, 47] := rfl

theorem cannotSwap (law : SubmitRun.Law) (q t s)
    (seen : Completed q t ⟨.immediate, false, true, false⟩ s) :
    ¬ Completed q t ⟨.immediate, false, false, true⟩ s := by
  intro later
  have used := ((law.2.2.2.2.1 _ _ _).2.2 s).mpr seen
  have selected := (law.2.2.2.2.2 _ _ _ _).mp used
  have clash := (selected.unique _ _ _ later).2.2
  cases clash

end MVCC.SubmitRun.Client
