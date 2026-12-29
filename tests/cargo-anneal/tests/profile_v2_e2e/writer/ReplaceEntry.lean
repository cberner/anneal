-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReplaceState
import WriterCut
import RedbKernel

namespace Replace
open Trusted.MirSemantics Trusted.Framework Update.Machine

def reads := [47, 40, 40, 104, 106, 40, 40, 104, 14, 108]
def writes := [64, 57, 15, 17]

noncomputable def before : Option State :=
  match engine.boot input with
  | .ok x => EmptyEdit.first engine resume 2440 reads x
  | _ => none

theorem reached : before = some taken := by
  unfold before engine
  simp only [← SlotScan.first]
  redb_kernel_refl

end Replace
