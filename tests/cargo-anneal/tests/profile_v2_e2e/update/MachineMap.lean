-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MachineEmpty

namespace Update.Machine
open Spec Dispatch TreeFlow TreeFlow.Grow TreeEdit PageLog

variable {fixed : Bool} {c : Config} {cmp : Compare} {pick : Separator}
    {ins del : Direct.Instance} {post : Post}

theorem inserts (code : Connected fixed ins del)
    (seen : Call.Coverage fixed c cmp pick ins del post) :
    Inserts fixed c cmp pick ins post := by
  intro σ a x d contract live h t f sum k v start op success
  obtain ⟨w, g, ret, allowed, space, cfg, root, right, key, val, check, _⟩ :=
    Direct.Primitive.ofInsert _ _ _ _ _ _ _ _ _ _ success
  obtain ⟨ps, issued, _, ⟨es, entered, _, child⟩, published, _, all⟩ :=
    (seen.2 σ a x d contract live).2.1 h t w g start cfg root right allowed space
  refine ⟨w, g, ret, cfg, root, check, key, val, ps, es, issued, entered, ?_⟩
  subst c k v
  apply clients (code.1 _ _ _ _)
  intro visit r _ actual run
  have stack := (child visit).mp run
  have log := (published visit stack).2
  refine ⟨log, ?_⟩
  intro after writes
  obtain ⟨_, done, _, read, published⟩ :=
    all ⟨visit, _, after⟩ ⟨stack, log, writes⟩
  exact ⟨actualRead actual read, actualCell actual done, published⟩

theorem deletes (code : Connected fixed ins del)
    (seen : Call.Coverage fixed c cmp pick ins del post) :
    Deletes fixed c cmp pick del post := by
  intro σ a x d contract live h t f k sum start typed op success
  obtain ⟨j, w, g, ret, allowed, space, cfg, root, single, ok, _, _, seek⟩ :=
    Direct.Primitive.ofDelete _ _ _ _ _ _ _ _ _ success
  have deleted := (seen.2 σ a x d contract live).2.2.2 h t j w g sum k
    start typed cfg root single ok (Feed.sampled seek) allowed space
  obtain ⟨i, v, _, route, hit⟩ := deleted.2.2
  have recorded := hit.2.2.2
  have accounts := recorded.1
  have all := recorded.2.2.2
  refine ⟨j, w, g, ret, i, v, route, hit.1, hit.2.1,
    accounts.page.trans root, accounts, ?_⟩
  intro m changes cell
  apply clients (code.2 c _ k)
  intro visit r events actual run suffix held after closed writes release
  have before : m.before =
      (Call.deleteMethod fixed c (w.up j).t k sum.toNat t.rows.length).before := by
    unfold m Call.deleteMethod
    rw [accounts.page]
  rw [before] at closed
  have result := all ⟨changes, events, suffix, cell, visit, held, after⟩
    ⟨run, closed, writes, release⟩
  have reply := result.2.2.2.2
  have guard := reply.2.2.2
  exact ⟨result.1, result.2.2.1, reply.1, result.2.1,
    actualRead actual reply.2.2.1, guard.1, guard.2.1, actualCell actual reply.2.1,
    guard.2.2⟩

theorem maps (code : Connected fixed ins del)
    (seen : Call.Coverage fixed c cmp pick ins del post) :
    Maps fixed c cmp pick ins del post :=
  ⟨empty code seen, creates code seen, misses code seen,
    inserts code seen, deletes code seen⟩

end Update.Machine
