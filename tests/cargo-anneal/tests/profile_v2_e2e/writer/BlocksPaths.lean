-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BlocksApply
import BlocksWalk

namespace Miss
open WriterPage (page)
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Update Update.Machine
open Direct.Example (backend)
open Hit (engine c image before body held resolve resume)
open Descent.Client
open Update.Descent

noncomputable def lower : Frame.Code :=
  ⟨Direct.Path.eraseLeaf false, Frame.atLeaf false false
    ⟨c, page, image, 3, page⟩ key unit⟩
noncomputable def higher : Frame.Code :=
  ⟨Direct.Path.deletion false, Frame.pass false true c page image key unchanged⟩

private theorem low : Blocks.Local lower inner := by
  apply Blocks.Walk.checked
  exact (.call rfl (.call rfl (.call rfl (.call rfl (.call rfl
    (.jump rfl (.call rfl (.jump rfl (.jump rfl (.call rfl
      (.done rfl rfl rfl rfl rfl rfl)))))))))))

private theorem high : Blocks.Local higher outer := by
  apply Blocks.Walk.checked
  exact (.call rfl (.check rfl (by exact Nat.succ_pos _)
    (.jump rfl (.call rfl (.jump rfl (.done rfl rfl rfl rfl rfl rfl))))))

theorem agrees : Agrees [outer, inner] := by
  refine ⟨⟨trivial, ?_⟩, ?_⟩
  · rintro p f ⟨rfl, rfl⟩
    exact ⟨low, rfl⟩
  · rintro p f ⟨rfl, rfl⟩
    exact ⟨high, rfl⟩

example (law : Blocks.Law true c key schedule (.miss leaf)) :
    Audit key (.miss leaf) engine 11 method body init schedule adapter
      resolve resume input :=
  byBlocks law agrees

end Miss
