-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BlocksTaken
import PhysicalSpec

namespace Update.Descent.LeafFrames
open Spec Dispatch TreeFlow TreeEdit PageLog Machine PlanDelete

-- Both the snapshot and the deferred erase return a guard through
-- these same two blocks of calls. Only the slot helper differs.
def outer (v : Data) : Blocks.Sample :=
  ⟨143, [0, 1, 2, 5, 6, 8], some 8, some v⟩

def middle (v : Data) : Blocks.Sample :=
  ⟨180, [0, 1, 2, 3, 4, 5, 8, 9, 10, 12, 21, 15, 16, 18, 20],
    some 20, some v⟩

theorem high (c : Config) (p : Page) (tail key : Bytes) (v : Data) :
    Blocks.Local ⟨Direct.Path.deletion false,
      Frame.pass false true c p (1 :: tail) key v⟩ (outer v) := by
  apply Blocks.Walk.checked
  exact (.call rfl (.check rfl (by exact Nat.succ_pos _)
    (.jump rfl (.call rfl (.jump rfl (.done rfl rfl rfl rfl rfl rfl))))))

theorem mid (s : Single) (key : Bytes) (v g : Data) :
    Blocks.Local ⟨Direct.Path.eraseLeaf false,
      Frame.atLeaf false true s key (success (.fields [v, absent, g]))⟩
      (middle (Guard.reply v g)) := by
  apply Blocks.Walk.checked
  exact .call rfl (.call rfl (.call rfl (.call rfl (.call rfl (
    .jump rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl (
    .jump rfl (.jump rfl (.jump rfl (.jump rfl
    (.done rfl rfl rfl rfl rfl rfl))))))))))))))

end Update.Descent.LeafFrames
