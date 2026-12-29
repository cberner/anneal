-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FinishPath

namespace FinishFeed.FinishBranch
open CutState

private def boot := redb_checkpoint (pack (prepare false))
private noncomputable def p0 := unpack (query false) boot

private theorem entered : engine.boot (query false) = .ok p0 := by
  redb_kernel_refl

-- Stop at the finisher's call to the branch builder.
private noncomputable def reach1 :=
  part false (fun _ => atCode 144 50) 590 p0 (some ([], []))
private def hint1 := redb_checkpoint (pack (reach1.map Prod.fst))
private noncomputable def p1 := unpack (query false) hint1

private theorem jump1 : reach1 = some (p1, building false) := by
  redb_kernel_refl

private theorem span1 :
    Completes false p1 (building false) → Completes false p0 (some ([], [])) :=
  before (stop := (fun _ => atCode 144 50)) (n := 590) jump1

-- Split the builder at block 31 before checking the return.
private noncomputable def reach2 :=
  part false (fun _ => atCode 50 31) 1100 p1 (building false)
private def hint2 := redb_checkpoint (pack (reach2.map Prod.fst))
private noncomputable def p2 := unpack (query false) hint2

private theorem jump2 : reach2 = some (p2, building false) := by
  redb_kernel_refl

private theorem span2 :
    Completes false p2 (building false) → Completes false p1 (building false) :=
  before (stop := (fun _ => atCode 50 31)) (n := 1100) jump2

private theorem finished : Completes false p2 (building false) := by
  refine ⟨2450, ?_⟩
  redb_kernel_refl

theorem checked : Fulfilled false :=
  ⟨p0, entered, span1 (span2 finished)⟩

end FinishFeed.FinishBranch
