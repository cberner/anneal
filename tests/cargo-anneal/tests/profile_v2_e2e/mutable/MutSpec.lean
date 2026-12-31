-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutTreeSpec
import MutReadSpec
import MutDeleteSpec
import MutNeighborSpec
import MutFlushSpec
import MutInsertSpec

namespace MutCursor

structure Law : Prop where
  wrappers : Wrappers
  opening : Opening
  browsing : Browsing
  removing : Removing
  normalizing : Normalizing
  flushing : Flushing
  inserting : Inserting

end MutCursor
