-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PlanMiss
import PlanInsert
import PlanErase
import WordOrder
import Lex

namespace Update.Plan
open Spec TreeFlow

theorem checks {fixed c cmp pick ins del} (order : KeyOrder c cmp)
    (forward : Machine.Forward fixed c cmp pick ins del (Output fixed c cmp)) :
    Checks fixed c cmp pick ins del :=
  ⟨empty forward.1, create forward.2.1, miss order forward.2.2.1,
    added forward.2.2.2.1, erased forward.2.2.2.2⟩

end Update.Plan
