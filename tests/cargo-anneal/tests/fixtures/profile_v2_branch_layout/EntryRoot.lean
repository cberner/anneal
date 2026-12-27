-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryRootSpec

namespace Direct.Publish
open Spec Dispatch TreeFlow PlanDelete TreeFlow.RemovePath

theorem empty (byte : Bool) (c : Config) (n : Nat) :
    Writes byte c n .empty none := by
  intro old
  cases byte <;> exact .jump rfl (.jump rfl (.cut ⟨rfl, _, _, rfl, rfl, rfl⟩))

theorem keep (byte : Bool) (c : Config) (n : Nat) (q : Page) :
    Writes byte c n (.tree q) (some (q, stale)) := by
  intro old
  cases byte <;> exact .jump rfl (.call rfl (.jump rfl
    (.cut ⟨rfl, _, _, rfl, rfl, rfl⟩)))

theorem promote (byte : Bool) (c : Config) (n : Nat) (x : Child) :
    Writes byte c n (.child x) (some x) := by
  intro old
  cases byte <;> exact .jump rfl (.call rfl (.jump rfl
    (.cut ⟨rfl, _, _, rfl, rfl, rfl⟩)))

-- The second count and subtraction occur after the builder returns.
-- The branch that checks the resulting length has to agree with the
-- earlier capacity calculation before the helper can publish a root.
private theorem checked (byte : Bool) (a : Cut) (tag : Nat) (u old : Data)
    (pos : ¬a.n < a.ids.length) :
    let sel := Data.tagged tag [u]
    Tail byte (present (header a.q 999 a.kept)) 68
      (pack [(1, helper a.c), (2, pendingLeaf a.page sel),
        (3, .word a.kept), (10, .bytes a.page), (11, sel), (12, a.rd),
        (39, writable a.q), (1000, old)])
      ([.call 50 [a.rd] (.word a.n),
        Event.call 115 [sel] (.word a.ids.length)] ++
        complete byte a.q a.kept ++ [.call 20 [.bytes a.page] unit]) := by
  cases byte <;> exact .call rfl (.call rfl (.check rfl pos (.yes rfl rfl
    (.call rfl (.call rfl (.call rfl (.jump rfl (.call rfl (
    .jump rfl (.cut ⟨rfl, _, _, rfl, rfl, rfl⟩))))))))))

theorem retained (byte : Bool) (a : Cut) (tag : Nat) (u old : Data)
    (fit : a.ids.length ≤ a.n) :
    let sel := Data.tagged tag [u]
    Rebuild byte (present (header a.q 999 a.kept)) (leaf byte a sel) 0
      (Finish.initial a.c old (pendingLeaf a.page sel) a.kept)
      (read byte a) := by
  have pos := Nat.not_lt_of_ge fit
  cases byte <;> refine .jump rfl (.call rfl (.call rfl (.call rfl (.call rfl
    (.cut ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, ?_⟩)))))
  all_goals
    refine .call rfl (.call rfl (.check rfl pos (.call rfl (.call rfl (
      .call rfl (.call rfl (.call rfl (.jump rfl (.jump rfl
      (.jump rfl (.trim [1, 2, 3, 10, 11, 12, 39, 1000] ?_)))))))))))
  · exact checked false a tag u old pos
  · exact checked true a tag u old pos

end Direct.Publish
