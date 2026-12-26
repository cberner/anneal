-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import SplitBranchSplit

/-!
Eight header bytes, 24 bytes per child and five per separator.
A branch needs three keys before it can be split.
-/

namespace SplitTest
open Trusted.MirSemantics Captured

private theorem run_branch_exact :
    QueryRun.check (service 119) (unit true) (input true 3) 400
      (answer false) = true := by
  decide +kernel

theorem branch_exact : Decision true 3 119 false :=
  result valid_branch_3 run_branch_exact

end SplitTest
