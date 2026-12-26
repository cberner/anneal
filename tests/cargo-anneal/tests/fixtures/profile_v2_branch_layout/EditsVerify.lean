-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Expected
import EditsSpec
import HeaderLaws
import EditTrace
import SpaceProofs
import SpaceRouteInsert
import EditPatch
import InsertRouteProofs
import EditViewsProofs

namespace Edits
open Spec PageInput Captured Trusted.MirAst Trusted.MirSemantics
open Anneal.MirWp Anneal.MirSymExec.V2.ProgramExec

theorem reopen : Reopen := by
  intro c p page out xs ys i v h small hk hv
  let next : Store := fun _ => some out
  let ⟨leaf, _⟩ := h.2.2.2.2.2.2 next rfl
  let ⟨_, bs, _, _, _, actual⟩ :=
    Header.cached c next p ys out leaf rfl (h.1.symm ▸ small) hk hv
  exact ⟨bs, actual⟩

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · decide
  · intro i b h
    cases i with
    | zero => injection h with he; subst he; exact Header.constructor.safe
    | succ i => cases h
  · exact ⟨rfl, ⟨body_0, Header.constructor.1, rfl, fun q hv =>
      (Header.constructor.2.2 q hv).2⟩, Header.cached, LeafEdit.space_law,
      Space.insert, Space.replace,
      LeafEdit.patch_law, LeafEdit.replace_law, LeafEdit.insert_law,
      EditUpdate.key, EditUpdate.value, EditTrace.replace, EditTrace.insert,
      reopen, EditViews.check, SpaceRoute.insert, SpaceRoute.replace, EditRoute.replace,
      EditRoute.patch, InsertRoute.insert⟩

end Edits
