-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutSpec
import MutPublic
import MutSearch
import MutObserve
import MutDelete
import MutNormalize
import MutFlush
import MutInsert
import MutSession
import MutExact
import MutGuards

namespace MutCursor

theorem law : Law :=
  ⟨wrappers, opening, browsing, removing, normalizing, flushing, inserting,
    peeking, changing, closing, progress, sessions, exactlyOnce, afterError, guardLaw⟩

end MutCursor
