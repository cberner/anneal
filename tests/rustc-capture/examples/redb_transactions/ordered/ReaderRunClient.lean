-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderRun

namespace MVCC.ReaderRun.Client
open TagRun MirEvidenceTxReadMir

theorem start (lost failed) : (outer lost failed).passes := by
  cases lost <;> cases failed <;> rfl

theorem allocated (lost) : (acquire lost).passes := by cases lost <;> rfl

theorem track (r) : (register r).passes := by cases r <;> rfl

theorem pair (failed) : (snapshot failed).passes := by cases failed <;> rfl

theorem page (present failed) : (tree present failed).passes := by
  cases present <;> cases failed <;> rfl

theorem table (failed) : (directory failed).passes := by cases failed <;> rfl

theorem newTransaction (failed) : (build failed).passes := by cases failed <;> rfl

theorem create : guard.passes := by rfl

theorem release : destructor.passes := by rfl

theorem freed : deallocate.passes := by rfl

-- No reference to the pager means no tracker call. A poisoned
-- unwrapped lock does not have a normal deallocation return.
example : check body_guardDrop ⟨put blank 1 (.guard 0), blank⟩ 40 =
    some ([0, 0], ⟨.plain, [], [], []⟩) := by rfl
example : check body_deallocate ⟨blank, returns [(0, true)]⟩ 40 = none := by rfl

end MVCC.ReaderRun.Client
