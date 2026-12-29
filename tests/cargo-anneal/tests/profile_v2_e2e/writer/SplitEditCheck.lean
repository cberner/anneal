-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SplitEditReturn
import SplitEditClient
import TraceAdding

namespace SplitEdit
open CallPause

-- The final execution checks the branch builder, separator drop,
-- public guard and new header after the same recursive return.
theorem checkedPlan : check = true := by
  refine full located pathValid ?_
  redb_kernel_refl

theorem exercisePlan : Split := fromService checkedPlan

-- Link the pre-pop reads to the call's actual destination and
-- the same public return that checked the private page versions.
private theorem delivered : view.abi.reg child 14 = some received := by
  redb_kernel_refl

open Update.Descent.Client

theorem publicationSites : Issued task view s0 child posts :=
  (projections (w := task) (a := view) observed).2

-- The same batch, reported by insert_helper itself instead of
-- the nested conditional release, must not pass.
example : ¬ Issued task view s0 child [(onSplit.drop 2, plan.q.subtree)] := by
  intro wrong
  have bad := congrArg (List.map Prod.fst) (publicationSites.unique wrong)
  cases bad

theorem allReturns : ReturnedAll :=
  replay positioned observed delivered checkedPlan

example : ∃ n out, Update.Machine.Caller.invoke engine resume input n = some out ∧
    Update.Table.Result true Hit.c Spec.compareWords Direct.Example.backend
      start key (some value) plan.q caller out := by
  obtain ⟨out, n, works, _⟩ := exercisePlan
  exact ⟨_, _, works 0, allReturns _ _ (works 0)⟩

end SplitEdit
