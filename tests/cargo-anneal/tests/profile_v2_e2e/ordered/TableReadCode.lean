-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableReadSpec
import ProfileTransfer

namespace TableRead
open Dispatch Spec

theorem code : Code := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, Dispatch.agree rfl⟩
  · intro tb
    cases tb <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem forward (tb fixed : Bool) (name tree : Data) (k : Bytes) :
    Forward (program tb) fixed name tree k := by
  have id (x : Option Data) : x.bind (fun v => some v) = x := by
    cases x <;> rfl
  cases tb <;> cases fixed
  all_goals
    refine ⟨_, rfl, rfl, ?_⟩
    intro f mapper
    exact id _

end TableRead
