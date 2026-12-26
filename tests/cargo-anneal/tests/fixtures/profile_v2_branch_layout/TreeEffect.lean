-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TreeEffectSpec
import PageBase

namespace TreeFlow
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

variable {c : Config} {d : Directory} {s : Store} {p q : Page}

theorem verified (pages : PageLog.Law) (support : Supported c) (free : Disjoint d)
    (base : Present c s d) {rs : List Request} (ready : Prepared c d rs) :
    Verified c d s rs :=
  ⟨ready, pages c d s rs support free base ready⟩

theorem freshThenRetire {a : Op} {node : Node} (newPage : Ready c d q a)
    (fresh : Fresh d q) (was : d p = some node) :
    Prepared c d [⟨q, a⟩, ⟨p, .retire⟩] := by
  have ne := different fresh was
  exact ⟨newPage, ⟨node, (away _ _ ne).trans was⟩, trivial⟩

end TreeFlow
