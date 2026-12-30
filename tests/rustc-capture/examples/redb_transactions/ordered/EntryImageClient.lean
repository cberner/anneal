-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryImage

namespace MVCC.EntryImage.Client

theorem absent (law : Law) {M} (i : Invocation M) : ¬Started i none := by
  intro start
  obtain ⟨_, eq, _⟩ := law.2 _ i _ start
  cases eq

theorem zero (law : Law) {M} (i : Invocation M) : ¬Started i (some 0) := by
  intro start
  obtain ⟨_, eq, _⟩ := law.2 _ i _ start
  cases eq

end MVCC.EntryImage.Client
