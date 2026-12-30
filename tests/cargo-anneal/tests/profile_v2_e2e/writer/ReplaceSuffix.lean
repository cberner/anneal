-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReplaceStart
import ReplaceState
import CallBoundary
import SlotStep
import RedbKernel

namespace Replace
open Trusted.MirSemantics Update.Machine CallPause

theorem suffix :
    checkWith task method init (fun x => tail test 3 3600 (linked task x) taken) =
      true := by
  simp only [task, test, engine, ← SlotScan.engine]
  redb_kernel_refl

end Replace
