-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import RangeView

namespace RangeView
open Trusted.MirSemantics Captured

example : ValidEntryArgsTb body_1 (query true false 0 true) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

example : check true false 0 true true = true := by decide +kernel
end RangeView
