-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Trusted.MirAst
import Trusted.MirSemantics

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- `set` returns from every valid call. -/
def specs : SpecsV2 :=
  {
    safety := fun _ _ => True
    property := fun p =>
      ∃ b, Trusted.MirSemantics.getElem? p.bodies 0 = some b ∧
        b.identity = "rust-path-v1::set" ∧
        ∀ q, ValidEntryArgsV2 b q → ∃ cm,
          BehaviorV2 (entryProgForBody p 0) q (.returned ⟨.unit, cm⟩)
  }

end Spec
