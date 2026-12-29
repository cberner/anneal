-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublishRootSpec
import PublishRepair
import Init.Data.List.Lemmas

namespace Update.Publish
open Spec Dispatch TreeFlow TreeFlow.RemovePath PageLog
open TreeFlow.Rebuild (Grant)

variable {j : Job} {g : Grant} {w : Direct.Cuts.Path} {c : Config}
  {d : Directory} {u : Reply} {byte : Bool} {n : Nat}

-- Only the original leaf may reach the root with a pending leaf.
-- After even one parent, promotion, an unfinished branch and an
-- ordinary subtree are the only possibilities.
private theorem original {later : Job} (pending : (w.up j).r = .leaf later) :
    later = j := by
  cases w with
  | leaf =>
    change j.reply = .leaf later at pending
    unfold Job.reply at pending
    cases h : j.a.choice <;> rw [h] at pending <;> cases pending
    rfl
  | branch w e lower =>
    cases e with
    | redirect => cases pending
    | drop f | inner _ _ _ _ _ f | spare _ _ _ _ f | merge _ _ _ _ _ f =>
      cases f <;> cases pending

private theorem response (cfg : j.a.c = c)
    (fromLeaf : ∀ a, u = .leaf a → a = j)
    (room : Direct.Cuts.Space c d g u) :
    let es := Direct.Replay.services byte c n u g.p
    services byte c n j.a.p g.p u.arg = some es ∧
      root j.xs g.buf es u.arg = some (Direct.Cuts.install g u).2 := by
  cases u with
  | empty | tree | child => exact ⟨rfl, rfl⟩
  | leaf a =>
    have eq := fromLeaf a rfl
    subst a
    have same : g.p = j.a.q := room.1
    subst c
    dsimp only [Direct.Replay.services, Reply.arg, Direct.Cuts.install]
    rw [same]
    constructor
    · rw [pendingLeaf, services, selector]
      rfl
    · rw [pendingLeaf, root, selector]
      rfl
  | branch a =>
    dsimp only [Direct.Replay.services, Reply.arg, Direct.Cuts.install]
    constructor
    · rw [Parts.result, pendingBranch, services]
      change (do
        let b ← group a.result
        some (Direct.Publish.branch byte c b g.p n)) = _
      rw [parts]
      rfl
    · rw [Parts.result, pendingBranch, root]
      have read : group (.tagged 3 [Data.vector a.children, .vector a.separators]) =
          some a := parts a
      rw [read, Direct.Publish.branch, List.reverse_append]
      rfl

theorem closed {old guard es cell rs}
    (cfg : j.a.c = c) (room : Direct.Cuts.Space c d g (w.up j).r) :
    let u := (w.up j).r
    Closed byte c n j g old (Guard.reply u.arg guard) es cell rs ↔
      es = Direct.Replay.services byte c n u g.p ∧
      Direct.Replay.Stored byte c n u g.p old cell ∧
      rs = (Direct.Cuts.install g u).2 := by
  obtain ⟨calls, spent⟩ := response (n := n) (byte := byte) cfg
    (fun _ h => original h) room
  constructor
  · rintro ⟨arg, eq, got, ended, writes⟩
    have same : (w.up j).r.arg = arg := Option.some.inj eq
    subst arg
    have chosen := Option.some.inj (got.symm.trans calls)
    subst es
    exact ⟨rfl, ended, Option.some.inj (writes.symm.trans spent)⟩
  · rintro ⟨rfl, done, rfl⟩
    exact ⟨_, rfl, calls, done, spent⟩

end Update.Publish
