-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DirectoryHeads

namespace MVCC.DirectoryHeads.Client
open Isolation PublicMap
open GuardOps (State)

-- The selected root is decodable even after every owner but this
-- particular table or iterator has gone away.
theorem retained {f : File} {x : State} {i h v} (proof : Head f x)
    (owner : x.owns i h v) : OrderedTrees.Directory f x.store v.root := by
  obtain ⟨g, atI, _, snap⟩ := owner
  exact proof.held _ (.inl ⟨i, g, atI, snap⟩)

end MVCC.DirectoryHeads.Client
