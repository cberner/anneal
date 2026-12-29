-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MergeEditReturn
import MergeEditClient
import TraceCutting

namespace MergeEdit
open CallPause

-- At the entry to the repair body the location already matches.
-- Reusing that target still requires at least one transition.
example : CutState.atCode 196 0 s6 = true ∧
    CutState.checkpoint 196 0 65 64 s6 = false := by
  constructor
  · redb_kernel_refl
  · rfl

-- Finish by checking the promotion, the caller and the guard
-- against the exact return of the recursive deletion.
theorem checkedPlan : check = true := by
  refine full located pathValid ?_
  redb_kernel_refl

theorem exercisePlan : Merged := fromService checkedPlan

-- Link the pre-pop reads to the call's actual destination and
-- the same public return that checked the private page versions.
private theorem delivered : view.abi.reg child 11 = some promoted := by
  redb_kernel_refl

open Update.Descent.Client

theorem publicationSites : Issued task view s0 child posts :=
  (projections (w := task) (a := view) observed).2

-- Keep the helper, retirement order and payloads. Charge the
-- parent's release to the earlier call that freed its sibling.
noncomputable def wrongSite : List Posting :=
  [(onSlot, leafCharge), (onBuild, Update.Machine.Payment.batch plan.q 1 2),
   (onFree 195, Update.Machine.Payment.batch plan.q 2 3),
   (onFree 195, Update.Machine.Payment.batch plan.q 3 4)]

example : wrongSite.map Prod.snd = posts.map Prod.snd := rfl

example : ¬ Issued task view s0 child wrongSite := by
  intro wrong
  have bad := congrArg (List.map Prod.fst) (publicationSites.unique wrong)
  cases bad

theorem allReturns : ReturnedAll :=
  replay positioned observed delivered checkedPlan

example : ∃ n out, Update.Machine.Caller.invoke engine resume input n = some out ∧
    Update.Table.Result true Hit.c Spec.compareWords Direct.Example.backend
      start SplitEdit.key none plan.q caller out := by
  obtain ⟨out, n, works, _⟩ := exercisePlan
  exact ⟨_, _, works 0, allReturns _ _ (works 0)⟩

end MergeEdit
