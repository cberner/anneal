-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublishRun

namespace MVCC.PublishSite
open PublishRun TypedCalls MirEvidencePublishMir

-- FromResidual returns the error through a different local at
-- each site. Decode the returned origin from the actual call.
def origin (log : List Flow.Event) : Option Publication.Error :=
  match log.getLast? with
  | some (.returned (.result 7)) => some .check
  | some (.returned (.result 22)) => some .shrink
  | some (.returned (.result 39)) => some .hold1
  | some (.returned (.result 45)) => some .disk1
  | some (.returned (.result 53)) => some .flush1
  | some (.returned (.result 62)) => some .hold2
  | some (.returned (.result 68)) => some .disk2
  | some (.returned (.result 75)) => some .flush2
  | some (.returned (.result 105)) => some .resize
  | _ => none

def Law :=
  ∀ a t, Uses body_publish (failure a).path t → origin t.events = some a.site

end MVCC.PublishSite
