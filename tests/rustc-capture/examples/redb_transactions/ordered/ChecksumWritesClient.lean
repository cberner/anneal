-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ChecksumWrites

namespace MVCC.ChecksumWrites.Client
open Spec (Bytes)

-- Two children have exactly two checksum slots. An update cannot
-- include a child page number or turn a leaf into a branch.
theorem two : Slots ([2, 0, 1, 0] ++ List.replicate 60 0) (List.replicate 32 0) ∧
    ¬Slots ([2, 0, 1, 0] ++ List.replicate 60 0) (List.replicate 33 0) := by
  unfold Slots
  decide

theorem leaf (tail sums : Bytes) : ¬Slots (1 :: tail) sums := by
  intro h
  have tag : (1 : BitVec 8) = 2 := Option.some.inj h.1
  exact (by decide : (1 : BitVec 8) ≠ 2) tag

end MVCC.ChecksumWrites.Client
