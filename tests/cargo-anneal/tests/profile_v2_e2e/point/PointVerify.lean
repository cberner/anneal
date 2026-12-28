-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PointLaws
import PointExamples
import SeparatorVerify

namespace Point
open Trusted.MirSemantics

theorem verify : UnitTheoremV2 ⟨Captured.program, specs⟩ := by
  let ⟨scope, width, profile, nonempty, entry, unique, safety, property⟩ := Separator.verify
  exact ⟨scope, width, profile, nonempty, entry, unique, safety,
    property, ⟨rfl, rfl, rfl, rfl⟩, production⟩

end Point
