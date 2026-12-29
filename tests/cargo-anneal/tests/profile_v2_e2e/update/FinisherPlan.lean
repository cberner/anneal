-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FinisherSpec
import PlanRouteSpec

namespace Update.Descent.Finisher
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open PlanDelete
open Direct.Replay (Ended tick)
open Direct (newHeader)

variable {σ τ : Type}

-- Use the same native deletion, grant and header in the finish step.
-- Every plan for a successful deletion already has this evidence.
theorem prepared {fixed : Bool} {c : Config} {pick : Separator}
    {db : Direct.Backend τ} {b : Direct.Instance} {x : τ} {d : Directory}
    {sum : BitVec 128} {h : Nat} {t : View} {k v : Bytes}
    {g : Rebuild.Grant} {post : Post} {i : Nat}
    {j : RemovePath.Job} {w : Direct.Cuts.Path}
    (obs : Call.Deleted db fixed b c pick post x d h t k sum j w g) :
    let before := (Call.deleteMethod fixed c (w.up j).t k sum.toNat t.rows.length).before
    Supply.Ready ⟨j, g, before⟩ fixed c
      (Plan.removed fixed c k (t.rows.length - 1) j w g i v).q := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨⟨r, ran⟩, all⟩⟩ := obs
  obtain ⟨_, es, rs, cell, _, result, _⟩ := all r ran
  have closed := ran.2.1
  rw [result.1, es, rs, cell] at closed
  obtain ⟨arg, ok, svc, ended, root⟩ := closed
  have eq : (w.up j).r.arg = arg := Option.some.inj ok
  subst arg
  intro before arg n event
  simp only [Plan.removed, List.mem_cons, List.not_mem_nil, or_false] at event
  rcases event with eq | eq | eq
  · cases eq
  · cases eq
  · cases eq
    exact ⟨svc, root, _, ended, rfl⟩

end Update.Descent.Finisher
