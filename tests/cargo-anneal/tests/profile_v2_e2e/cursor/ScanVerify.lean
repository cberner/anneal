-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanLaws
import ScanLoans
import ScanExamples
import PointVerify
import Expected

namespace Scan
open Trusted.MirSemantics

-- Extend the point-search and separator receipt. Every cursor probe
-- uses the same specialization of position or child_for_key as get.
theorem verify : Expected.claim := by
  let ⟨scope, width, version, nonempty, entry, unique, safe, base⟩ := Point.verify
  exact ⟨scope, width, version, nonempty, entry, unique, safe, base, claim⟩

end Scan
