-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Expected
import RouteSpec
import RouteCodeProofs
import FillInput
import ProposalProofs
import RoutePaths
import HeaderLaws

namespace Route
open Spec PageInput Captured Trusted.MirAst Trusted.MirSemantics
open Anneal.MirWp Anneal.MirSymExec.V2.ProgramExec

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · decide
  · intro i b h
    cases i with
    | zero => injection h with he; subst he; exact Header.constructor.safe
    | succ i => cases h
  · exact ⟨rfl, ⟨body_0, Header.constructor.1, rfl, fun q hv =>
      (Header.constructor.2.2 q hv).2⟩, Header.cached,
      RouteCode.law, TreeFlow.Fill.law, TreeFlow.Proposal.law, paths⟩

end Route
