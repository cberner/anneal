-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageLineage

namespace MVCC.PageLineage.Client
open Reclaim PageEvents PublicMap TableBytes

-- Replacing bytes and restoring their original value still requires
-- a private page. Comparing just the two final images would miss it.
theorem touched (law : Law) {f : File} {now id : Nat} {h j : Work}
    {x y : MemoryOps.State} {v : PageEvents.Version}
    (ok : Sound (api f).config now id h) (ready : MemoryOps.Aligned (api f).config h x)
    {base : Spec.Store} (trace : Run f base h x v j y)
    (cache : Consistent h.disk.arena.store base)
    {delivered : Delivery} (visit : delivered ∈ v) {image : Spec.Bytes}
    (alive : readAt base v delivered.target = some image) :
    number delivered.target ∈ j.ledger.members := by
  have origin := (law _ _ _ _ _ _ _ _ _ ok ready trace).1 cache _ _ alive
  exact origin.resolve_right (fun old => old.2 delivered visit rfl)

end MVCC.PageLineage.Client
