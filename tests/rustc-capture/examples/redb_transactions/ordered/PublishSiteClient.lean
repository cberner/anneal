-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublishSite

namespace MVCC.PublishSite.Client
open PublishRun TypedCalls MirEvidencePublishMir

-- Both failures preserve the visible slots and force invalidation.
-- Their controller records cannot be interchanged.
theorem distinct (law : Law) {a b t} (ran : Uses body_publish (failure a).path t)
    (different : a.site ≠ b.site) : ¬Uses body_publish (failure b).path t := by
  intro other
  exact different (Option.some.inj ((law a t ran).symm.trans (law b t other)))

def disabled : Outcome.Policy := ⟨some true, false, false, fun _ => rfl⟩

example : ¬Reachable disabled .flush1 := fun h => by cases h
example : ¬Reachable disabled .resize := fun h => by cases h
example : Reachable disabled .flush2 := trivial
example : Reachable { disabled with two := true } .flush1 := rfl

end MVCC.PublishSite.Client
