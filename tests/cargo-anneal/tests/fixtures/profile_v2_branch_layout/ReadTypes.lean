-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CountSpec
import SharedTypes

namespace ReadTypes
open ReadMir Trusted.MirSemantics Trusted.MirAst

private theorem valid : Checked program.bodies (.leaf, .leaf) := by
  refine step rfl ?_
  refine step rfl ?_
  refine step rfl ?_
  refine step rfl ?_
  refine step rfl ?_
  refine step rfl ?_
  refine step rfl ?_
  refine step rfl ?_
  refine step rfl ?_
  refine step rfl ?_
  refine step rfl ?_
  exact ⟨_, rfl⟩

theorem all : programRecTysAdmittedV2 program = true := checked rfl valid

theorem count : BodyStaticAdmittedTb program body_3 = true := by
  unfold BodyStaticAdmittedTb programRecTysAndVTablesAdmittedV2
  rw [all]
  rfl

theorem key : BodyStaticAdmittedTb program body_7 = true := by
  unfold BodyStaticAdmittedTb programRecTysAndVTablesAdmittedV2
  rw [all]
  rfl

theorem keyEnd : BodyStaticAdmittedTb program body_1 = true := by
  unfold BodyStaticAdmittedTb programRecTysAndVTablesAdmittedV2
  rw [all]
  rfl

theorem valueEnd : BodyStaticAdmittedTb program body_2 = true := by
  unfold BodyStaticAdmittedTb programRecTysAndVTablesAdmittedV2
  rw [all]
  rfl

theorem valueRange : BodyStaticAdmittedTb program body_4 = true := by
  unfold BodyStaticAdmittedTb programRecTysAndVTablesAdmittedV2
  rw [all]
  rfl

theorem ranges : BodyStaticAdmittedTb program body_6 = true := by
  unfold BodyStaticAdmittedTb programRecTysAndVTablesAdmittedV2
  rw [all]
  rfl

theorem valueStart : BodyStaticAdmittedTb program body_8 = true := by
  unfold BodyStaticAdmittedTb programRecTysAndVTablesAdmittedV2
  rw [all]
  rfl

theorem keyStart : BodyStaticAdmittedTb program body_9 = true := by
  unfold BodyStaticAdmittedTb programRecTysAndVTablesAdmittedV2
  rw [all]
  rfl

theorem entry : BodyStaticAdmittedTb program body_5 = true := by
  unfold BodyStaticAdmittedTb programRecTysAndVTablesAdmittedV2
  rw [all]
  rfl

end ReadTypes
