-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UpdateCheckSpec
import UpdateRunInsert
import UpdateRunDelete
import ServiceCover
import FeedObserved
import PointLaws

namespace Update
open Spec TreeFlow

theorem executes {fixed c cmp pick ins del}
    (types : fixed = true → Point.Types fixed c)
    (order : KeyOrder c cmp) (pages : PageLog.Law)
    (implementation : Implementation c pick ins del)
    (law : Law fixed c cmp pick ins del)
    (insert : Direct.Inserted (!fixed) ins c pick)
    (remove : Direct.Deleted (!fixed) del c pick) :
    Executes fixed c cmp pick ins del :=
  fun _ read =>
    let put := runsInsert types order pages implementation.1 law.2.1 insert read
    let cut := runsDelete order implementation.2.1 implementation.2.2 law.2.2 remove read
    let seen := Call.coverage types order pages implementation.2.2 put cut
    ⟨⟨⟨probes order, seen⟩,
      ⟨Service.cover order implementation.2.2 seen put cut,
        Feed.verified seen, Feed.observed order pages implementation.2.2 seen⟩⟩, put, cut⟩

theorem native (pages : PageLog.Law)
    (proof : Production) (direct : Direct.Successful) : Native := by
  have ok := proof.1.2.2.2.2
  constructor
  · intro c
    have pair := direct.2.2.1 c
    exact executes (fun _ => ⟨rfl, rfl⟩)
      (WordOrder.total { c with valueWidth := some 8 })
      pages (ok c).1 (proof.2.2.2.1 c) pair.1 pair.2
  · intro c
    have pair := direct.2.2.2.1 c
    exact executes (fun h => nomatch h)
      (ByteKeys.total { c with keyWidth := none, valueWidth := none })
      pages (ok c).2 (proof.2.2.2.2 c) pair.1 pair.2

end Update
