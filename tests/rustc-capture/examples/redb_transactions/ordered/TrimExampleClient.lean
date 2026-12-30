-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TrimExample
import TrimLiveClient

namespace MVCC.TrimExample.Client

example (t : TypedCalls.Call) : (attempt t true).route.error = some .resize := rfl
example (t : TypedCalls.Call) : (attempt t false).route.error = none := rfl

-- Swapping the actual nested result for an empty first pass cannot
-- justify a resize in a fresh memory record.
theorem noResize (t : TypedCalls.Call) :
    ¬PublishRun.Reachable (TrimLive.policy (some true) false (some (.empty, t))) .resize :=
  fun bad => by cases bad

end MVCC.TrimExample.Client
