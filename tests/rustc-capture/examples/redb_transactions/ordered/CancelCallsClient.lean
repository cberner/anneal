-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CancelCalls

namespace MVCC.CancelCalls.Client

theorem storage (law : Law) (old ps) :
    ∃ s, Bound .clear old ps ⟨.implicitDrop, true, none⟩ s ∧
      s.undo = none ∧ UndoCalls.read s.exit = some true ∧
      Cancellation.returned true s.outer.events = some none := by
  obtain ⟨s, ok⟩ := (law .clear old ps ⟨.implicitDrop, true, none⟩).1
  have seen := (law _ _ _ _).2 s ok
  refine ⟨s, ok, ?_, seen.exit, seen.returned⟩
  have stop := seen.undo
  cases hit : s.undo with
  | none => rfl
  | some => rw [hit] at stop; cases stop

theorem forced (law : Law) {old ps s}
    (logged : Bound .openTable old ps ⟨.poisoned, false, none⟩ s) :
    ¬Bound .openTable old ps ⟨.explicitAbort, false, none⟩ s := by
  intro wrong
  have first := ((law _ _ _ _).2 s logged).returned
  have second := ((law _ _ _ _).2 s wrong).returned
  change Cancellation.returned false s.outer.events = some (some true) at first
  cases first.symm.trans second

end MVCC.CancelCalls.Client
