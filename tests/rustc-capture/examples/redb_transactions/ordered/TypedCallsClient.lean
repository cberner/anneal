-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TypedCalls

namespace MVCC.TypedCalls.Client
open MirView

-- A captured trail and final locals admit just one complete vector
-- of switch replies. This applies across any number of back edges.
theorem different (law : Law) {b name p n m left right} {t : Call}
    (matchBody : Matches b name p)
    (first : native b n (entry 0 left) = t.exit)
    (second : native b m (entry 0 right) = t.exit) : left = right :=
  let fixed := (law _ _ _ matchBody).2.1
  (fixed _ _ _ first).1.symm.trans (fixed _ _ _ second).1

theorem cut {b n ds pc env left log} {t : Call}
    (later : native b n (entry 0 ds) = .next pc env left log) :
    native b n (entry 0 ds) ≠ t.exit := by
  rw [later]
  intro bad
  cases bad

end MVCC.TypedCalls.Client
