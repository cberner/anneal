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
Four header bytes and ten bytes per pair, including both offsets.
The one-pair exception applies even when the payload exceeds capacity.
-/

namespace SplitTest
open Trusted.MirSemantics Captured

theorem valid_leaf_2 :
    ValidEntryArgsTb (if false then body_1 else body_0) (input false 2) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

private theorem run_leaf_split :
    QueryRun.check (service 23) (unit false) (input false 2) 400
      (answer true) = true := by
  decide +kernel

theorem leaf_split : Decision false 2 23 true :=
  result valid_leaf_2 run_leaf_split

end SplitTest
