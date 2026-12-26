-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DispatchLeafSpec

namespace Dispatch
open Spec BuildMir

def loop (vs : List Data) : Regs :=
  put (put (put empty 33 (some (.vector vs))) 21 (some (writer 0))) 10
    (some (grant 0))

theorem rows (xs : List Entry) :
    Run body_0 (ok (grant 0)) 14 (loop (xs.map pair))
      (xs.map (append 0) ++ [complete 0]) := by
  induction xs with
  | nil =>
    refine .jump rfl (.jump rfl (.jump rfl (.call rfl (.jump rfl (.done rfl rfl)))))
  | cons x xs ih =>
    refine .jump rfl (.jump rfl (.call rfl (.jump rfl ?_)))
    exact .trim [10, 21, 33] ih

theorem leaf (c : Config) (xs : List Entry) (h : payload xs < 2 ^ 64) :
    Leaf c xs := by
  constructor
  · unfold Trace leafEvents newLeaf
    have len : (xs.map pair).length = xs.length := by simp only [List.length_map]
    rw [← len]
    refine .jump rfl (.check rfl (Nat.not_le_of_gt h) (.call rfl ?_))
    refine .call rfl (.jump rfl (.jump rfl (.jump rfl (.call rfl ?_))))
    refine .jump rfl (.call rfl (.jump rfl (.jump rfl ?_)))
    exact .trim [10, 21, 33] (rows xs)
  · unfold Trace
    exact .call rfl (.done rfl rfl)

end Dispatch
