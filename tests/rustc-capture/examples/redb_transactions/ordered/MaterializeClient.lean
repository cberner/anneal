-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Materialize

namespace MVCC.Materialize.Client
open Reclaim Isolation Isolation.Driver QueueIndex

-- Insert the bookkeeping step in a history, without giving it an
-- independent choice of page numbers or an allocator transition.
theorem step (law : Law) {x vs rs f s w} (ready : Input x vs rs) (active : x.active w)
    {z t xs c d} (run : LiveDriver.Run f z t xs x s c d) :
    let y := numbered x rs
    LiveDriver.Run f z t (xs ++ [⟨x, s, .service .admin, y, s⟩]) y s c d ∧
    Matches y .immediate .data rs := by
  have h := law _ _ _ ready
  exact ⟨run.snoc (h.2.2.2 f s w active) (.quiet trivial), h.1⟩

end MVCC.Materialize.Client
