-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import RedbTb
import PackingPlan
import RedbKernel

namespace TbPacking
open Trusted.MirAst Trusted.MirSemantics PackingPlan

-- Run the same packing loop with retags enabled. Check the result
-- before growth and on either side of the page-size boundary.
private noncomputable def plan (q : Query) : Option (List Val) :=
  match RedbTb.run Captured.program.entryDefId q 1200 with
  | .done (.returned ⟨.vec p cap len, cm⟩) => ranges p cap len cm
  | _ => none

example : plan (query 2 2 none none 25) = some [] := by redb_kernel_refl
example : plan (query 2 4 none none 25) = some [.range 0 2] :=
  by redb_kernel_refl
example : plan (query 2 4 none none 24) = some [.range 0 1, .range 1 2] :=
  by redb_kernel_refl

end TbPacking
