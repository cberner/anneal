-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BatchSpec

namespace TreeFlow.Rebuild
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget LeafCall

def saved (a : Source) (x : Slot) (q : Page) :=
  Dispatch.pack [(5, .bytes a.v), (19, .word x.i), (406, writable q),
    (417, (result x q none).saved)]

private theorem finish (a : Source) (x : Slot) (q : Page) (bs : Bytes) :
    Run body_102 (success (result x q none).arg) 228 (saved a x q)
      (built q :: guarded a q bs x.i) := by
  exact .call rfl (.call rfl (.call rfl (.call rfl (.call rfl (.call rfl
    (.jump rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl
    (.done rfl rfl))))))))))))

private theorem release (a : Source) (x : Slot) (q : Page) (bs : Bytes) :
    Run body_102 (success (result x q none).arg) 208
      (Dispatch.pack [(1, helper a.c), (2, old a), (5, .bytes a.v),
        (13, rd a), (19, .word x.i), (20, boolean x.found),
        (407, success (writable q))])
      (retire a x ++ built q :: guarded a q bs x.i) := by
  cases x with
  | mk i found right own =>
    cases found with
    | false =>
      exact .call rfl (.jump rfl (.jump rfl (.call rfl (.jump rfl
        (.trim [5, 19, 406, 417] (finish a ⟨i, false, right, own⟩ q bs))))))
    | true =>
      cases own with
      | false =>
        exact .call rfl (.jump rfl (.call rfl (.jump rfl (.call rfl (.jump rfl
          (.call rfl (.call rfl (.jump rfl (.jump rfl
          (.trim [5, 19, 406, 417] (finish a ⟨i, true, right, false⟩ q bs)))))))))))
      | true =>
        exact .call rfl (.jump rfl (.call rfl (.jump rfl (.call rfl (.jump rfl
          (.call rfl (.jump rfl (.call rfl (.call rfl (.jump rfl
          (.jump rfl
          (.trim [5, 19, 406, 417] (finish a ⟨i, true, right, true⟩ q bs)))))))))))))

theorem whole (a : Source) (x : Slot) (xs : List Entry) (q : Page) (bs : Bytes)
    (small : ¬divide a.c xs) :
    after a x (result x q none) (single a x xs q bs) := by
  unfold single
  rw [List.append_assoc, List.append_assoc]
  exact .call rfl (.no rfl small (.call rfl (.jump rfl (.jump rfl
    (.trim [1, 2, 5, 13, 19, 20, 407] (release a x q bs))))))

end TreeFlow.Rebuild
