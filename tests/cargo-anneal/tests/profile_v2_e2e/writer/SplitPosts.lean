-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SplitEditCheck
import TraceEnds

namespace SplitEdit
open Update.Descent.Client

private theorem entered :
    beginCall test view (84, 5, 10) 800 = some s0 := by
  redb_kernel_refl

-- The worker builds the new branch after insert_helper returns.
-- Its last write makes the completed branch visible to the caller.
def onRoot : CallStack :=
  [(63, 63, 5), (50, 31, 2), (84, 24, 10), (34, 4, 2), (7, 1, 15)]

private theorem returned :
    endCall test view 8192 child = some [(onRoot, plan.q.root)] := by
  redb_kernel_refl

theorem publications : CompleteCall test view (posts ++ [(onRoot, plan.q.root)]) :=
  throughCall (w := task) entered publicationSites returned

-- Even a complete descent leaves the root publication outstanding.
example : ¬ CompleteCall test view posts := by
  intro short
  have bad := congrArg List.length (publications.unique short)
  cases bad

-- Attribute the final publication to the earlier release site.
-- This preserves each request, its batch and its order.
example : ¬ CompleteCall test view (posts ++ [(onSplit, plan.q.root)]) := by
  intro wrong
  have bad := congrArg (List.map Prod.fst) (publications.unique wrong)
  cases bad

example : ∃ n out s, test.e.boot test.q = .ok s ∧
    Update.Machine.Caller.invoke engine resume input n = some out ∧
    Through test view s out (posts ++ [(onRoot, plan.q.root)]) ∧
    Update.Table.Result true Hit.c Spec.compareWords Direct.Example.backend
      start key (some value) plan.q caller out := by
  obtain ⟨s, boot, ⟨n, out, works⟩, every⟩ := publications
  exact ⟨n, out, s, boot, works, every _ _ works, allReturns _ _ works⟩

end SplitEdit
