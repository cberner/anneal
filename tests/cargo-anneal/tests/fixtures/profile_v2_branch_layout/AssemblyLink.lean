-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageSequence
import CallerProofs
import LeafExecProofs
import EditTrace
import EraseTraceProofs

namespace Assembly
open Spec PageLog

-- Each operation and the page log refer to the same MIR programs.
-- Instantiate the composition theorem with the checked operation laws.
theorem calls : ∀ c d s rs,
    Supported c → Disjoint d → Present c s d → Prepared c d rs →
    Checked Calls c d s rs := by
  intro c d s rs supported free present ready
  exact linked LeafExecProof.law EditTrace.insert EditTrace.replace
    (EraseTrace.single Header.cached) (EraseTrace.bulk Header.cached) c d s rs
    (law c d s rs supported free present ready).1

theorem dispatch : ∀ c d s rs,
    Supported c → Disjoint d → Present c s d → Prepared c d rs →
    Checked (fun c s p op => Supplied c op ∧ Calls c s p op) c d s rs := by
  intro c d s rs supported free present ready
  exact supplied _ _ _ _ _ ready (calls c d s rs supported free present ready)

end Assembly
