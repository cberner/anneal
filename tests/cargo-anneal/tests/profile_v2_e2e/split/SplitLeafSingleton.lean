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

theorem valid_leaf_1 :
    ValidEntryArgsTb (if false then body_1 else body_0) (input false 1) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

private theorem run_leaf_singleton :
    QueryRun.check (service 13) (unit false) (input false 1) 400
      (answer false) = true := by
  decide +kernel

theorem leaf_singleton : Decision false 1 13 false :=
  result valid_leaf_1 run_leaf_singleton

end SplitTest
