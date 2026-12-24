-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import Trusted.MirAst
import Trusted.MirModel
import Trusted.MirSemantics.RunEndTb
import RunEndTbSanity

/-!
# Positive Sanity Check for a Plain Tree Borrows Run in Guard-Mutation CI

`RunEndTbSanity` checks that the rules permit some runs. Some guards are about
the line that permits one of these. This check is for them.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- A run may write a byte through `x: &mut u8`. -/
theorem positive_sanity_run_plain :
    let st := endState [endMut endByte] [endPtr 1] [endMemory 1 [1]]
      [endMemory 1 [2]]
    tbCallerSafe [] st none ⟨st.mem.allocations⟩ = true :=
  rfl

end GuardMutation
