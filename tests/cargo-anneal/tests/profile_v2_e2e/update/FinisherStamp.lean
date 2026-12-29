-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FinisherSpec
import EntryReplay
import PublishRepair

namespace Update.Descent.Finisher
open Spec Dispatch TreeFlow TreeEdit PageLog Machine PlanDelete
open Direct.Replay (Ended tick)
open EditCheck

private theorem positions (xs : List Nat) :
    Publish.positions (many xs) = some xs := by
  change Publish.items Publish.index (xs.map Data.word) = some xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, Publish.items]
    dsimp only [Publish.index, bind, Option.bind]
    rw [ih]

variable {src : Supply} {c : Config} {b : Bool}

-- The observations do not prescribe the contents of the new root
-- cell. Run the selected constructor with its captured operands to
-- derive that value before comparing with the two live reads.
theorem stamped {edit : Reply} {st}
    (h : stamp c (edit.edit src) = some st) :
    ∃ es, Publish.services b c st.count src.job.a.p src.grant.p st.reply = some es ∧
      Ended b (tick b 0 (Finish.initial c src.before st.reply st.count)) es st.root := by
  cases edit with
  | empty =>
    cases h
    exact ⟨[], rfl, Direct.Replay.empty b c 0 src.grant.p src.before⟩
  | keep p n =>
    cases h
    exact ⟨_, rfl, Direct.Replay.keep b c n src.grant.p p src.before⟩
  | promote x n =>
    cases h
    exact ⟨_, rfl, Direct.Replay.promote b c n src.grant.p x src.before⟩
  | branch parts n =>
    cases h
    refine ⟨_, ?_, Direct.Replay.rebuilt b c parts src.grant.p n src.before⟩
    dsimp only
    rw [Parts.result, pendingBranch, Publish.services]
    change (do
      let a ← Publish.group parts.result
      some (Direct.Publish.branch b c a src.grant.p n)) = _
    rw [Publish.parts]
    rfl
  | leaf image ids single =>
    dsimp only [Reply.edit, stamp] at h
    split at h
    · rename_i fit
      split at h
      · rename_i i
        cases h
        exact ⟨_, rfl, Direct.Replay.retained b
          ⟨c, src.job.a.p, image, [i], src.grant.p⟩ 0 (.word i) src.before fit.1⟩
      · cases h
        refine ⟨_, ?_, Direct.Replay.retained b
          ⟨c, src.job.a.p, image, ids, src.grant.p⟩ 1 (indices ids) src.before fit.1⟩
        dsimp only [stampLeaf]
        rw [pendingLeaf, Publish.services, positions]
        rfl
      · cases h
    · cases h

end Update.Descent.Finisher
