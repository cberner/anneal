-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TagRun

namespace MVCC.TagRun.Client
open TypedCalls MirEvidenceTxReadMir

-- The first call in TableTree clones the pager. Only the second
-- returns a Result. Moving that reply to the clone leaves the
-- actual Try argument without a tag.
def table (site : Nat) (error : Bool) : Inputs := ⟨blank, put blank site (.result error)⟩

example : check body_tableTree (table 1 true) 16 =
    some ([1], ⟨.result true, [(1, true)], [4], []⟩) := by rfl

example : check body_tableTree (table 0 true) 16 = none := by rfl
example : check body_tableTree (table 1 true) 4 = none := by rfl

example : reply (put blank 3 (.control false)) .plain
    "core::ops::FromResidual::from_residual"
    [.move ⟨3, [.variant 1, .field 0 0]⟩] = none := by rfl

theorem unique (law : Law) {b name p a n ds r t u}
    (link : MirView.Matches b name p) (checked : check b a n = some (ds, r))
    (other : Seen b p a t u) : u = r :=
  (law _ _ _ link _ _ _ _ checked).2.2 _ _ other

end MVCC.TagRun.Client
