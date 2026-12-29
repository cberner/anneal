-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TraceHit
import GuardRemove
import FrameDelete

namespace Hit
open WriterPage (page)
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog PlanDelete Update Update.Machine
open Direct.Example (backend)
open Descent.Client

theorem continued {ps}
    (cuts : Frame.CutCalls false true c key saved job.start ps) :
    Frame.forwarded false true c key saved job.start values := by
  obtain ⟨childFrames, ⟨eq, done⟩, _⟩ := cuts
  unfold Frame.Stacked at eq
  subst childFrames
  let s : Single := ⟨c, page, image, 1, page⟩
  have a := Guard.atTip (key := key) (g := saved) (own := true) false s
  have b := Guard.pass (c := c) (p := page) (page := image) (key := key)
    (g := saved) (result := subtree page) false true rfl
  have inside := Frame.run a
  have same : s.a.completed (one s.i) true true s.a.choice = subtree page := by
    dsimp only [s]
    redb_kernel_refl
  rw [same] at inside
  have outer := Frame.run b
  exact ⟨onlyChild done, executed inside, executed outer⟩

end Hit
