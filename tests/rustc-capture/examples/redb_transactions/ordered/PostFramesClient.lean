-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PostFrames

namespace MVCC.PostFrames.Client

theorem skipped (law : Law) {b p ps ds} {s : Stack} (branch : s.resumed.path[1]? = some 0) :
    ¬Bound b (p :: ps) ds s := by
  intro ok
  rw [((law b _ _).1 s ok).path] at branch
  cases branch

theorem extra (law : Law) {b ds} {s : Stack} (branch : s.resumed.path[1]? = some 1) :
    ¬Bound b [] ds s := by
  intro ok
  rw [((law b _ _).1 s ok).path] at branch
  cases branch

theorem omitted {b p ps ds} {s : Stack} (empty : s.calls = []) : ¬Bound b (p :: ps) ds s := by
  intro op
  have order := op.order
  rw [empty] at order
  cases order

end MVCC.PostFrames.Client
