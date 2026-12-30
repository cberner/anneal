-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TransactionReplace
import CallBoundary
import CutPrepare

namespace TransactionReplace
open Trusted.MirSemantics Update.Machine CallPause

noncomputable def start := origin task method init

-- Pause just after get_page_mut returns the same directory page.
-- This tests the recursive call location on the byte-slice worker.
-- Keep the observation log empty through the private-page acquisition.
def acquired (s : State) :=
  match s.frames with
  | f :: _ => f.defId == 99 && f.blockIdx == 65 && f.stmtIdx == 0
  | _ => false

noncomputable def reach (x : State) :=
  if Nat.beq (test.e.depth x) 3 then untilAt test 3 acquired 3200 x else none

end TransactionReplace
