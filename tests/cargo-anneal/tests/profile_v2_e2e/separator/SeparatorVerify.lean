-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Proof
import SeparatorExit

namespace Separator
open Trusted.MirSemantics

theorem law : Law ByteMir.program ByteMir.tbProgramMeta := by
  refine ⟨rfl, rfl, ?_, rfl, ByteMir.body_0, ByteMir.body_3, rfl, rfl, rfl, rfl, ?_⟩
  · decide
  intro cm l n r m xs ys ok x y
  dsimp only
  intro lt
  let ⟨valid, exactRun⟩ := Entry.execute (a := ⟨l, n⟩) (b := ⟨r, m⟩) ok x y
  let ⟨same, contents⟩ := reads x y
  refine ⟨valid, ?_, contents, routes lt⟩
  rw [same]
  exact exactRun

theorem verify : UnitTheoremV2 ⟨Captured.program, specs⟩ := by
  let ⟨scope, width, profile, nonempty, entry, unique, safety, property⟩ := Proof.verify
  exact ⟨scope, width, profile, nonempty, entry, unique, safety, property, law⟩

end Separator
