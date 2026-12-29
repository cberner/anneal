-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MergeEditCheck
import TraceEnds

namespace MergeEdit
open Update.Descent.Client

private theorem entered :
    beginCall test view (86, 5, 8) 800 = some s0 := by
  redb_kernel_refl

-- Promotion installs the merged child directly. The worker has
-- already published every page and every retirement.
private theorem returned : endCall test view 8192 child = some [] := by
  redb_kernel_refl

theorem publications : CompleteCall test view posts := by
  have done := throughCall (w := task) entered publicationSites returned
  rw [List.append_nil] at done
  exact done

example : ∃ n out s, test.e.boot test.q = .ok s ∧
    Update.Machine.Caller.invoke engine resume input n = some out ∧
    Through test view s out posts ∧
    Update.Table.Result true Hit.c Spec.compareWords Direct.Example.backend
      start SplitEdit.key none plan.q caller out := by
  obtain ⟨s, boot, ⟨n, out, works⟩, every⟩ := publications
  exact ⟨n, out, s, boot, works, every _ _ works, allReturns _ _ works⟩

end MergeEdit
