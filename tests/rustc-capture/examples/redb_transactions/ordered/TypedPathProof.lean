-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TypedPathClient
import UniquePath
import ControllerPathProof
import TypedStepsProof

namespace MVCC.TypedPath
open MirView TypedCalls
open ControllerPath (Walk Returned decisions)

theorem steps {b s t} (w : Walk (advance b none) s t) : TypedSteps.Steps b s t := by
  induction w with
  | nil => exact .nil
  | step _ ih => exact .more ih

theorem checked {b name p M} {x : Input M} {t : Call} (link : Matches b name p)
    (call : Returned b x.machine x.holds x.before x.blocks x.after t.log t.state) :
    Checked b p x t := by
  have used := (TypedSteps.iffUses b (decisions x.blocks) t).mp (steps call.native)
  obtain ⟨n, exactRun⟩ := used.1
  refine ⟨used, call, ⟨n, exactRun, ?_⟩, ?_, ?_⟩
  · rw [← used.2]
    exact ((TypedCalls.law _ _ _ link).2.2.2.2 n t exactRun).1
  · intro _ read act y frame done
    exact done.2 _ _ read frame _ _ rfl call.applied
  · intro _ read test act post frame result
    exact result _ _ read frame _ _ rfl call.applied

theorem law : Law := by
  intro b name p link M x actual
  obtain ⟨log, e, raw, _, _⟩ :=
    ControllerPath.law _ _ _ link M _ _ actual.model _ _ _ actual.start actual.run
  have seen : Checked b p x ⟨log, e⟩ := checked link raw
  refine ⟨⟨_, seen⟩, ?_, fun single _ _ second => samePath single second actual.run⟩
  intro t used
  have eq : t = ⟨log, e⟩ := (TypedSteps.law b).2 _ |>.2 _ _ used seen.used
  exact eq.symm ▸ seen

end MVCC.TypedPath
