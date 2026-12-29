-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import QueueIndex
import PageListClient

namespace MVCC.QueueIndex.Client
open Isolation.Driver

-- An empty system row still makes a get succeed. A pagination gap
-- blocks the third part. Two encodings of the same page cannot be
-- counted as two independent retirements.
def sample : List Row := [⟨⟨4, 0⟩, []⟩, ⟨⟨4, 2⟩, [42]⟩]
def encoded : File := [([4, 0, 0, 0, 0, 0, 0, 0,
  2, 0, 0, 0, 0, 0, 0, 0], PageListCodec.Client.padded)]

theorem checks :
    check 5 .system sample = true ∧ present sample 4 0 ∧
    consecutive sample ⟨4, 2⟩ = false ∧ check 5 .data sample = false ∧
    check 3 .system sample = false ∧ check 5 .system sample.reverse = false ∧
    (load encoded).map (check 5 .data) = some false := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  unfold encoded
  rw [load, PageListCodec.stored, PageListCodec.Client.decode.2.2.2.2.1]
  rfl

end MVCC.QueueIndex.Client
