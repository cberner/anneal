-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CancelRecords

namespace MVCC.CancelCalls
open Writers TypedCalls
open WriterAbort (schedule actions)

variable {leak : Leak} {old : Bool} {pages : List Nat} {r : Cancellation.Input} {s : Stack}

theorem response (leak : Leak) (r : Cancellation.Input) :
    (WriterAbort.outer leak r).bind (Cancellation.returned (failed r)) = some r.returns := by
  cases r with
  | mk why io resize =>
    dsimp only [WriterAbort.outer, failed, Cancellation.Input.returns]
    cases why with
    | explicitAbort => rfl
    | poisoned => cases io || resize.getD false <;> cases leak <;> rfl
    | implicitDrop => cases io <;> cases resize.getD false <;> rfl

-- Only the implicit path has no nested drop. Its own final call
-- takes the remaining savepoints even on the storage-failure arm.
theorem inlineDrop (leak : Leak) (io resize inside) :
    let r := Cancellation.Input.mk .implicitDrop io resize
    (WriterAbort.outer leak r).map (List.flatMap (WriterAbort.operations inside)) =
      some (schedule inside r) := by
  cases io with
  | true => rfl
  | false =>
    dsimp only [WriterAbort.outer]
    cases resize.getD false <;> rfl

def innerOps (s : Stack) := (s.undo.map UndoCalls.ops).getD []

theorem expanded (ran : WriterAbort.outer leak r = some s.outer.events)
    (done : Checked r s.exit) :
    ops s r.cause = schedule (innerOps s) r := by
  have log := WriterAbort.enters leak r (innerOps s)
  rw [ran, Option.map_some] at log
  unfold Checked at done
  cases r with
  | mk why io resize =>
    cases why with
    | implicitDrop =>
      have inline := inlineDrop leak io resize (innerOps s)
      dsimp only at inline
      rw [ran, Option.map_some] at inline
      exact Option.some.inj inline
    | explicitAbort | poisoned =>
      change s.exit.events.flatMap (WriterAbort.operations []) = _ at done
      dsimp only [ops]
      rw [done]
      exact Option.some.inj log

theorem matched (logged : Rolled old pages r s.undo) :
    schedule (innerOps s) r = schedule (actions old r.io r.resize) r := by
  unfold Rolled at logged
  cases stopped : skip r with
  | true =>
    cases r with
    | mk why io resize =>
      cases why with
      | implicitDrop => cases io <;> first | rfl | cases stopped
      | _ => cases stopped
  | false =>
    rw [stopped] at logged
    cases eq : s.undo with
    | none => rw [eq] at logged; cases logged
    | some u =>
      rw [eq] at logged
      have same := Option.some.inj (logged.effects.symm.trans
        (WriterAbort.undoes old r.io r.resize))
      rw [innerOps, eq, Option.map_some, Option.getD_some, same]

theorem seen (ok : Bound leak old pages r s) : Seen leak old pages r s := by
  have log := outer ok
  have answer := response leak r
  rw [log, Option.bind_some] at answer
  have done := checked ok.exit
  have inner := rolled ok.undo
  refine ⟨log, answer, done, inner, ?_⟩
  intro created
  rw [expanded log done, matched inner]
  exact WriterAbort.effects _ _ _ _

theorem law : Law := fun _ _ _ _ => ⟨available _ _ _ _, fun _ => seen⟩

end MVCC.CancelCalls
