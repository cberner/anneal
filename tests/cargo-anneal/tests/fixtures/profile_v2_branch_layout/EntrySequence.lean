-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryInnerSpec
import EntrySend
import Init.Data.List.Lemmas

namespace Direct.Repair
open Spec Dispatch TreeFlow TreeFlow.Repair TreeFlow.RemovePath
open PageLog PlanDelete BuilderBudget

variable {a : Pair} {x : Child} {v : Parts} {out : Data} {es : List Event}
  {b : Bool} {stop : Resume.Next}

def pairArgs (a : Pair) (v : Parts) :=
  state (a.partialGroup v) (a.p.neighbor + 1) ++
    [(637, nested), (649, .bytes a.link)]

def vectorArgs (a : Pair) (v : Parts) (slot : Nat) (xs : List Data) :=
  Dispatch.pack (pairArgs a v ++ [(slot, .vector xs)])

-- There are two copies of each iterator. When the edited subtree
-- comes first, resume at push_key for the separator. Otherwise
-- the peer and separator have already been copied.
def resumeAt (b early : Bool) (a : Pair) (v : Parts) (out : Data) :=
  if early then Run (repair b) (success out) 349 (Dispatch.pack (pairArgs a v))
  else decideAt b (a.partialGroup v) out

variable {early : Bool}

private theorem vectorKeys (done : resumeAt b early a v out es) (xs : List Bytes) :
    Run (repair b) (success out) (if early then 346 else 364)
      (vectorArgs a v (if early then 678 else 721) (xs.map Data.bytes))
      (xs.map (callKey 34) ++ es) := by
  induction xs with
  | nil =>
    cases early with
    | true =>
      cases b <;> refine .jump rfl (.jump rfl
        (.trim [1, 2, 3, 4, 5, 32, 36, 577, 578, 579, 584, 598, 613, 637, 649] ?_))
      all_goals exact done
    | false =>
      cases b <;> refine .jump rfl (.jump rfl (.jump rfl
        (.trim [1, 2, 3, 4, 5, 32, 36, 577, 578, 579, 584, 598, 613, 637] ?_)))
      all_goals exact done
  | cons x xs ih =>
    let slot := if early then 678 else 721
    cases early <;> cases b <;> refine .jump rfl (.jump rfl (.call rfl (.jump rfl
      (.trim [1, 2, 3, 4, 5, 32, 36, 577, 578, 579, 584, 598, 613, 637, 649,
        slot] ?_))))
    all_goals exact ih

theorem vectorNodes (done : resumeAt b early a v out es) (xs : List Child) :
    Run (repair b) (success out) (if early then 340 else 358)
      (vectorArgs a v (if early then 662 else 706) (xs.map entryChild))
      (xs.map callNode ++ (v.keys.map (callKey 34) ++ es)) := by
  induction xs with
  | nil =>
    have cont := vectorKeys done v.keys
    let slot := if early then 678 else 721
    cases early <;> cases b <;> refine .jump rfl (.jump rfl (.jump rfl (.jump rfl
      (.trim [1, 2, 3, 4, 5, 32, 36, 577, 578, 579, 584, 598, 613, 637, 649,
        slot] ?_))))
    all_goals exact cont
  | cons x xs ih =>
    let slot := if early then 662 else 706
    cases early <;> cases b <;> refine .jump rfl (.jump rfl (.call rfl (.jump rfl
      (.trim [1, 2, 3, 4, 5, 32, 36, 577, 578, 579, 584, 598, 613, 637, 649,
        slot] ?_))))
    all_goals exact ih

end Direct.Repair
