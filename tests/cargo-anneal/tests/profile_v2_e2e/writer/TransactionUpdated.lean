-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TransactionBoundary

namespace TransactionReplace
open Trusted.MirSemantics Update.Machine CallPause

-- Both replacement branches meet here before the return path. The
-- checkpoint carries the mutated page and the still-active frames.
def updated (s : State) :=
  match s.frames with
  | f :: _ => f.defId == 99 && f.blockIdx == 78 && f.stmtIdx == 0
  | _ => false

noncomputable def edit := untilAt test 3 updated 2400 taken
private def hint2 := redb_checkpoint (CutState.pack edit)
noncomputable def applied := CutState.unpack input hint2

theorem reached : edit = some applied := by redb_kernel_refl

end TransactionReplace
