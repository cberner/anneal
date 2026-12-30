-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageEvents

namespace MVCC.PageHistory
open PublicMap PageEvents
open Update.Machine.Payment (History)
open Update.Descent.Versioned (Returned)

-- Number the physical deliveries of this invocation, relative to its
-- own starting cache. Keep repeated writes, including unchanged bytes.
def history (start log : PageEvents.Version) : History PageEvents.Version where
  state := fun n => start ++ log.take n
  writes := log.map fun d => (d.target, d.image)

def suffix (start held : PageEvents.Version) := held.drop start.length

def record (start held : PageEvents.Version) :=
  history start (suffix start held)

def Law :=
  (∀ base start log, (history start log).Valid (backend base)) ∧
  ∀ base c q start held,
    Returned (backend base) c q (record start held) held →
    held = start ++ suffix start held ∧
      (suffix start held).length = q.requests.length ∧
      (record start held).accepts (backend base) c q = true

end MVCC.PageHistory
