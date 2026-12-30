-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageCalls

namespace MVCC.PageCalls.Client
open Reclaim

-- Even the current reader forbids reusing its directory page for
-- the next root edit, independently of whether another reader exists.
theorem oldRoot (law : Law) {c now id h x}
    (ok : Sound c now id h) (link : MemoryOps.Aligned c h x)
    {v r} (seen : Image c.links h.disk v) (root : v.root = some r) :
    Removed x r.page false ∧ ¬Edit x r.page .root true := by
  have no := (law.2 _ _ _ _ _ ok link r.page).held v seen ⟨0, .root ⟨r, root, rfl⟩⟩
  exact ⟨no.1, no.2.2 _ _⟩

theorem exclusive (law : Law) {x p} (now : Removed x p true) : ¬Removed x p false := by
  intro later
  have test := (law.1 x p).2.2.1
  cases ((test true).mp now).symm.trans ((test false).mp later)

end MVCC.PageCalls.Client
