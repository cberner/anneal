-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import SplitTest

/-!
Eight header bytes, 24 bytes per child and five per separator.
A branch needs three keys before it can be split.
-/

namespace SplitTest
open Trusted.MirSemantics Captured

theorem valid_branch_2 :
    ValidEntryArgsTb (if true then body_1 else body_0) (input true 2) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

private theorem run_branch_pair :
    QueryRun.check (service 89) (unit true) (input true 2) 400
      (answer false) = true := by
  decide +kernel

theorem branch_pair : Decision true 2 89 false :=
  result valid_branch_2 run_branch_pair

end SplitTest
