-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutCopies

namespace MutCursor
open Spec
open Scan (Data ok absent present flag)

-- Separate the edit from the optional seek. A splice error poisons
-- the cursor, even on a final flush. A later read error occurs after
-- installation and must leave the new root in place.
inductive Complete (root : Data) (q : Gap Bytes) :
    Bool → Data → Data → State → List Event → Prop where
  | failed (reseek : Bool) (e : Error) :
    Complete root q reseek e.result e.result (lost root) []
  | finished : Complete root q false accepted accepted (clean root absent) []
  | found {pos log} (seek : Body .seek (clean root absent) [Scan.gap q] accepted
      (clean root pos) log) :
    Complete root q true accepted accepted (clean root pos) log
  | denied {log} (e : Error) (seek : Body .seek (clean root absent) [Scan.gap q] e.result
      (clean root absent) log) :
    Complete root q true accepted e.result (clean root absent) log

theorem consume_run {desc pos xs old ys copy after prev q root res out state tail reseek}
    (plan : CopyPlan desc pos xs old ys copy)
    (key : Bound desc after prev q)
    (finish : Complete root q reseek res out state tail)
    (before next : Data) (n : Nat) (has : n ≠ 0) :
    let run := contentsOf desc next prev (buffer xs) n
    Body .flush ⟨before, pos, present (box run), absent, false⟩ [flag reseek] out state
      ((⟨.bufferedNext, [.shared run], after, []⟩ :: (copy ++
        [⟨.splice, [.mutable (.shared before), old, .shared (buffer ys), .bits n],
          res, [.shared root]⟩])) ++ tail) := by
  intro run rest
  rw [List.append_assoc]
  refine .call (check before pos (present (box run)) _) rfl (.no has (.event rfl ?_))
  cases key
  case' down e => refine .call (copy_first e _) rfl ?_
  all_goals cases plan
  case' up.up =>
    refine .event rfl (.event rfl (.event rfl (.event rfl (.event rfl ?_))))
  case' down.down =>
    refine .event rfl (.event rfl (.event rfl (.event rfl (.event rfl (.event rfl ?_)))))
  all_goals
    refine .event rfl ?_
    cases finish with
    | failed => exact .call (poison root _) rfl (.jump (.done rfl))
    | finished => exact .jump (.done rfl)
    | found seek => exact .call (seek rest) rfl (.done rfl)
    | denied _ seek => exact .call (seek rest) rfl (.jump (.done rfl))

end MutCursor
