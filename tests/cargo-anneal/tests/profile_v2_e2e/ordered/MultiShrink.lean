-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiResizeSpec
import MultiEdit

namespace TableProgress.Multi.Map
open Spec Dispatch Point TableApi

theorem reductionLaw (n f) (k v : Key f) (raw tail sum m len cap) :
    reduction n k v raw tail sum m len cap := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨⟨rfl, .more 7 rfl (.more 8 rfl (.more 9 rfl (.more 8 rfl (
      .yes 15 rfl (Nat.succ_pos _) (.more 12 rfl (
      .no 24 rfl (Nat.not_lt_of_ge (Nat.succ_pos n))
      (.done 10 rfl rfl)))))))⟩, removeWrap ..⟩
  · intro large
    exact ⟨⟨rfl, .more 7 rfl (.more 8 rfl (.more 9 rfl (.more 8 rfl (
      .yes 15 rfl (Nat.succ_pos _) (.no 12 rfl (of_decide_eq_false rfl)
      (.no 2 rfl large (.more 12 rfl (.no 24 rfl (Nat.not_lt_of_ge (Nat.succ_pos n))
      (.done 10 rfl rfl)))))))))⟩, removeWrap ..⟩
  · intro small
    exact ⟨⟨rfl, .more 7 rfl (.more 8 rfl (.more 9 rfl (.more 8 rfl (
      .yes 15 rfl (Nat.succ_pos _) (.no 12 rfl (of_decide_eq_false rfl)
      (.yes 2 rfl small (.more 12 rfl (.more 11 rfl (
      .no 24 rfl (Nat.not_lt_of_ge (Nat.succ_pos n))
      (.done 10 rfl rfl))))))))))⟩, removeWrap ..⟩

end TableProgress.Multi.Map
