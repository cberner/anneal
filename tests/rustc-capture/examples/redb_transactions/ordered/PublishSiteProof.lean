-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublishSiteClient
import NativeWitness
import TypedCallsProof

namespace MVCC.PublishSite
open PublishRun

private theorem returned (f : Fault) :
    (Flow.trace PublishMir.publish (failure f).path).bind origin = some f.site := by
  obtain ⟨⟨shrink, two, shrunk, valid⟩, e, step⟩ := f
  change (Flow.trace PublishMir.publish (path shrink two e)).bind origin = some e
  cases shrink with
  | none =>
    have off : shrunk = false := by
      cases shrunk
      · rfl
      · cases valid rfl
    subst shrunk
    cases e <;> cases two <;> first
      | (change false = true at step; cases step)
      | rfl
  | some force =>
    cases e <;> cases force <;> cases two <;> first
      | (change false = true at step; cases step)
      | rfl

theorem law : Law := by
  intro a t used
  have result := returned a
  cases eq : Flow.trace PublishMir.publish (failure a).path with
  | none => rw [eq] at result; cases result
  | some log =>
    have link := Links.law.allPublishMir.link_publish
    rw [TypedCalls.same link eq used]
    rw [eq, Option.bind_some] at result
    exact result

end MVCC.PublishSite
