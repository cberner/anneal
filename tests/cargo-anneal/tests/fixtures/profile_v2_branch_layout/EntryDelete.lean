-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryUnique

namespace Direct
open Dispatch Spec TreeFlow PlanDelete

theorem noRoot {b : Instance} (code : b.code = Calls.deleteCode)
    (c : Config) (k : Bytes) (allow : Bool) : empty b c k allow := by
  apply returns
  rw [code]
  exact .jump rfl (.jump rfl (.done rfl))

-- Drop elaboration skips the empty guard and the subtree variant.
-- Neither value reaches finish_deletion.
theorem noMatch {b : Instance} (code : b.code = Calls.deleteCode)
    (c : Config) (p : Page) (page key : Bytes) (sum n : Nat) (allow : Bool) :
    miss b c p page key sum n allow := by
  apply returns
  rw [code]
  exact .jump rfl (.call rfl (.jump rfl (.jump rfl (.call rfl (
    .jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (
    .jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (
    .done rfl)))))))))))))))))

theorem removed {b : Instance} (code : b.code = Calls.deleteCode)
    (c : Config) (p : Page) (page key : Bytes) (sum n : Nat)
    (allow : Bool) (res root : Data) (positive : ¬n < 1)
    (wrote : ∃ events, Finish.Write c res (n - 1) events root) :
    remove b c p page key sum n allow res root := by
  apply returns
  rw [code]
  exact .jump rfl (.call rfl (.jump rfl (.jump rfl (.call rfl (
    .jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (
    .check rfl positive (.finish rfl rfl wrote (.jump rfl (.jump rfl (
    .jump rfl (.jump rfl (.done rfl)))))))))))))))))

end Direct
