-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FinishPath

namespace FinishFeed.FinishLeaf
open CutState

private def boot := redb_checkpoint (pack (prepare true))
private noncomputable def p0 := unpack (query true) boot

private theorem entered : engine.boot (query true) = .ok p0 := by redb_kernel_refl

-- Bound kernel reduction in the loop that skips the deleted row.
private noncomputable def reach1 :=
  part true onBudget 745 p0 (some ([], []))
private def hint1 := redb_checkpoint (pack (reach1.map Prod.fst))
private noncomputable def p1 := unpack (query true) hint1

private theorem jump1 : reach1 = some (p1, building true) := by
  redb_kernel_refl

private theorem span1 :
    Completes true p1 (building true) → Completes true p0 (some ([], [])) :=
  before (stop := onBudget) (n := 745) jump1

-- Stop at the finisher's call to the leaf builder.
private noncomputable def reach2 :=
  part true (fun _ => atCode 144 19) 1650 p1 (building true)
private def hint2 := redb_checkpoint (pack (reach2.map Prod.fst))
private noncomputable def p2 := unpack (query true) hint2

private theorem jump2 : reach2 = some (p2, building true) := by
  redb_kernel_refl

private theorem span2 :
    Completes true p2 (building true) → Completes true p1 (building true) :=
  before (stop := (fun _ => atCode 144 19)) (n := 1650) jump2

-- Cut once more inside the builder. Finish at the finisher return.
private noncomputable def reach3 :=
  part true (fun _ => atCode 54 16) 1120 p2 (building true)
private def hint3 := redb_checkpoint (pack (reach3.map Prod.fst))
private noncomputable def p3 := unpack (query true) hint3

private theorem jump3 : reach3 = some (p3, building true) := by
  redb_kernel_refl

private theorem span3 :
    Completes true p3 (building true) → Completes true p2 (building true) :=
  before (stop := (fun _ => atCode 54 16)) (n := 1120) jump3

private theorem finished : Completes true p3 (building true) := by
  refine ⟨2450, ?_⟩
  redb_kernel_refl

theorem checked : Fulfilled true :=
  ⟨p0, entered, span1 (span2 (span3 finished))⟩

end FinishFeed.FinishLeaf
