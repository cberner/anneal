-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublicDriver

namespace MVCC.PublicDriver.Client
open Reclaim Isolation PublicMap
open GuardOps (State)

theorem checked (law : Law) {f : File} {pool bits xs y t d}
    (init : Start f pool bits)
    (path : Run f (World.empty [] pool) (PhysicalDriver.initial bits pool) xs y t RangeLog.blank d) :
    y.current.user = (replay (api f) (World.empty [] pool)
      (xs.map Driver.Input.event)).visible :=
  (((law f).2 _ _ ((law f).1 pool bits init)).2 _ _ _ _ _ path).log.2.2.2.1.visible

-- A failure to take the reader lock leaves the visible snapshot
-- and the page service unchanged. The history includes the failure.
theorem failure (law : Law) {f : File} {pool bits} (init : Start f pool bits) :
    History (api f) (World.empty [] pool) [.read (.failed .lock)] (World.empty [] pool) := by
  let x := World.empty ([] : Rows) pool
  let s := PhysicalDriver.initial bits pool
  have failed : Invoke f x s (.client (.read (.failed .lock))) x s :=
    .read (.start (.early .lock))
  exact (((law f).2 _ _ ((law f).1 _ _ init)).2 _ _ _ RangeLog.blank _
    (.snoc .nil failed (.quiet trivial))).history

end MVCC.PublicDriver.Client
