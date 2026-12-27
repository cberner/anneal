-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryRootSpec
import Init.Data.List.Lemmas

namespace Direct.Publish
open Spec Dispatch TreeFlow PlanDelete TreeFlow.RemovePath

private def loop (b : Parts) (c : Config) (n : Nat) (old : Data)
    (localId : Nat) (remaining : List Data) :=
  pack [(1, helper c), (2, b.result), (3, .word n), (79, b.keysArg),
    (80, branchBuilder), (localId, .vector remaining), (1000, old)]

-- Iterate over the borrowed keys only after consuming every child.
-- Preserve the vector of keys across both loops. The owning
-- iterator is empty when its drop is reached.
private theorem keys (byte : Bool) (b : Parts) (c : Config)
    (n : Nat) (q : Page) (old : Data) (xs : List Bytes) :
    Tail byte (present (header q 999 n)) 47
      (loop b c n old 108 (xs.map Data.bytes))
      (xs.map (pushKey 34) ++ build byte q n) := by
  induction xs with
  | nil =>
    cases byte <;> exact .jump rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl
      (.jump rfl (.call rfl (.call rfl (.call rfl (.jump rfl
      (.jump rfl (.cut ⟨rfl, _, _, rfl, rfl, rfl⟩)))))))))))
  | cons x xs ih =>
    cases byte <;> exact .jump rfl (.jump rfl (.call rfl (.jump rfl
      (.trim [1, 2, 3, 79, 80, 108, 1000] ih))))

private theorem nodes (byte : Bool) (b : Parts) (c : Config)
    (n : Nat) (q : Page) (old : Data) (xs : List Child) :
    Tail byte (present (header q 999 n)) 40
      (loop b c n old 91 (xs.map entryChild))
      (xs.map push ++ (b.keys.map (pushKey 34) ++ build byte q n)) := by
  induction xs with
  | nil =>
    cases byte <;> refine .jump rfl (.jump rfl (.jump rfl (.jump rfl
      (.jump rfl (.trim [1, 2, 3, 79, 80, 108, 1000] ?_)))))
    · exact keys false b c n q old b.keys
    · exact keys true b c n q old b.keys
  | cons x xs ih =>
    cases byte <;> exact .jump rfl (.jump rfl (.call rfl (.jump rfl
      (.trim [1, 2, 3, 79, 80, 91, 1000] ih))))

theorem rebuilt (byte : Bool) (c : Config) (b : Parts) (q : Page) (n : Nat) :
    Writes byte c n (.branch b) (some (q, stale)) := by
  intro old
  change Rebuild byte (present (header q 999 n)) (branch byte c b q n) 0
    (Finish.initial c old b.result n) []
  unfold branch
  simp only [List.append_assoc]
  have len : b.children.length = b.nodes.length := List.length_map _
  cases byte <;> refine .jump rfl (.cut ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, ?_⟩)
  all_goals
    refine .jump rfl (.call rfl ?_)
    rw [← len]
    refine .call rfl (.jump rfl (.jump rfl
      (.trim [1, 2, 3, 79, 80, 91, 1000] ?_)))
  · exact nodes false b c n q old b.nodes
  · exact nodes true b c n q old b.nodes

end Direct.Publish
