-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TagImage
import ReaderRun

namespace MVCC.TagImage.Client

-- Even freshly constructed records cannot give this same acquisition
-- both a successful and a failed result.
theorem opposite {M} {i : Invocation M} {a b}
    (ok : Bound i (ReaderRun.acquire false) a)
    (failed : Bound i (ReaderRun.acquire true) b) : False := by
  have eq := congrArg TagRun.Report.result (ok.output.symm.trans failed.output)
  cases eq

end MVCC.TagImage.Client
