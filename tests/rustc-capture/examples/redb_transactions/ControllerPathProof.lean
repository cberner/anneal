-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ControllerPathClient
import ControllerSteps

namespace ControllerPath
open MirView

theorem projectedWalk {b name p} (link : Matches b name p) {s t}
    (walk : Walk (advance b none) s t) :
    Walk (projected p) (view s) (view t) := by
  induction walk with
  | nil => exact .nil
  | @step s t _ ih =>
    have next : view (advance b none s) = projected p (view s) := by
      cases s with
      | next pc e ds log => exact link.one _ _ _ _ _
      | _ => rfl
    rw [next] at ih
    exact .step ih

theorem law : Law := by
  intro b name p link Mem m holds model x vs y start raw
  obtain ⟨log, state, call⟩ := returned model start raw
  exact ⟨log, state, call, projectedWalk link call.native,
    fun _ _ _ frame => fold_eq frame call.applied []⟩

end ControllerPath
