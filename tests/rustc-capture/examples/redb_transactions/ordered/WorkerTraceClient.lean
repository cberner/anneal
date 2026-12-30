-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WorkerTrace

namespace MVCC.WorkerTrace.Client
open ReturnCode TypedCalls

-- A shorter record cannot hide a failed registration behind a
-- successful memory barrier.
theorem unique (law : Law) {t : Call} {r s : Report}
    (seen : inspect (t.events.filter keep) = some r)
    (raw : inspect t.events = some s) : r = s :=
  Option.some.inj ((law t r seen).symm.trans raw)

example : keep (.call 71 PublishMir.barrier.path []) = true := rfl
example : keep (.call 27 CommitMir.epilogue.path []) = true := rfl

end MVCC.WorkerTrace.Client
