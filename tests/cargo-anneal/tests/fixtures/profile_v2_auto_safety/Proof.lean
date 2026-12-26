-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Expected
import Anneal.AutoV2

namespace Proof

open Anneal.AutoV2

public theorem verify : Expected.claim := by
  refine ⟨rfl, programVerified_auto (autoProgram_each (by decide +kernel) ?_)
    True.intro⟩
  repeat (first | exact .nil | refine .cons (by decide +kernel) ?_)

end Proof
