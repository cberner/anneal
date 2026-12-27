-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryInstances
import EntrySuccess
import EntryRoundTrip
import TreeCheckVerify

namespace Direct
open Trusted.MirSemantics Captured

theorem checked : Production := production TreeCheck.production

theorem exampleRun : Example.RoundTrip := Example.roundTrip checked

theorem exampleInputs : Example.Progress := Example.progress checked

theorem verify : UnitTheoremV2 ⟨program, specs⟩ := by
  let ⟨scope, width, profile, present, entry, unique, safe, size, ctor, reader, _⟩ :=
    TreeCheck.verify
  exact ⟨scope, width, profile, present, entry, unique, safe, size, ctor,
    reader, checked, successful checked⟩

end Direct
