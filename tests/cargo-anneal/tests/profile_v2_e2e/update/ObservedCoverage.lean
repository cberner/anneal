-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ObservedCoverageSpec
import ObservedInsert
import ObservedDelete
import UpdateInsert
import UpdateProbe
import UpdateDeletePath
import EntryCuts
import EntryAscend
import LiftFit
import NearMerge
import DispositionProofs
import BuilderPlanProofs
import BatchInsert

namespace Update.Call
open Spec Dispatch TreeFlow TreeFlow.Grow TreeEdit PageLog
open TreeFlow.Rebuild (Grant)

variable {fixed : Bool} {c : Config} {cmp : Compare} {pick : Spec.Separator}
  {ins del : Direct.Instance} {post : Post}

theorem finishRoot {d s h v k} {j : RemovePath.Job} {w : Direct.Cuts.Path} {g : Grant}
    (order : KeyOrder c cmp) (keep : TreeCheck.Preserve c pick)
    (start : Starts c d s h v) (cfg : j.a.c = c) (top : (w.up j).t.p = v.root)
    (one : j.single = true) (sample : Sampled c cmp k true (w.up j).t)
    (legal : w.Allowed pick j d s) (room : Direct.Cuts.Space c (final d (w.up j).rs) g (w.up j).r)
    (sum : BitVec 128) :
    ∀ byte old, Direct.Replay.Stored byte c (v.rows.length - 1) (w.up j).r g.p old
      (RemovePath.endRoot (v.rows.length - 1) (Direct.Cuts.install g (w.up j).r).1) := by
  have erase := (Direct.Cuts.Path.checked legal).2
  have grant := Direct.Cuts.installed room
  have checked := (keep.2.2.2 j d s h v (w.up j).t (w.up j).hs
    (w.up j).r (w.up j).rs (w.up j).ids sum.toNat _ _ start cfg top
    (small start) erase grant).1
  have seen := (checked.2.2.2.2.2.2.2.2 one).1
  have look := (probes order _ _ _ _ _ _ _ start top seen).mp sample
  obtain ⟨_, _, ids, _⟩ := selected order start.1.2.2 one erase look
  have count : j.n = 1 := by rw [RemovePath.Job.n, ids]; rfl
  have result := checked.1.2.2
  rw [cfg, count] at result
  exact fun byte => Direct.Replay.writeFor byte start top result g room

theorem coverage (types : fixed = true → Point.Types fixed c)
    (order : KeyOrder c cmp) (pages : PageLog.Law) (keep : TreeCheck.Preserve c pick)
    (push : RunsInsert fixed c cmp pick ins post)
    (remove : RunsDelete fixed c cmp pick del post) :
    Coverage fixed c cmp pick ins del post := by
  have wrappers := Public.controllers fixed c
  constructor
  · intro s k key
    obtain ⟨seen, _, use⟩ := remove.1 k key
    obtain ⟨inner, outer⟩ := wrappers.2 absent absent k absent key
    obtain ⟨ran, all⟩ := through (m := cut fixed c absent k)
      (calls := fun _ => []) plain seen inner outer
    exact ⟨ran, fun _ obs => ⟨all _ obs, use s⟩⟩
  intro σ a x d contract live
  obtain ⟨fresh, putRun⟩ := push σ a x d contract live
  obtain ⟨miss, erase⟩ := remove.2 σ a x d contract live
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q buf k v input legal space
    obtain ⟨seen, _, ⟨y, wrote⟩, all⟩ := fresh q buf k v input legal space
    have key := typed (fun h => (types h).1) legal.1
    have value := typed (fun h => (types h).2) legal.2.1
    obtain ⟨inner, outer⟩ := wrappers.1 absent (present (header q 999 1)) k v absent key value
    obtain ⟨⟨visit, ran⟩, replies⟩ := through (m := put fixed c absent k v)
      (calls := fun _ => Direct.spawn c q k v (written c buf k v)) plain seen inner outer
    exact ⟨⟨(visit, y), ran, wrote⟩, fun _ obs => ⟨replies _ obs.1, (all _ obs.2).2⟩⟩
  · intro h t w g u start cfg top right allowed room
    obtain ⟨_, _, got, write⟩ := putRun h t w g start cfg top right allowed room
    have legal : Input u.a.c u.a.k u.a.v := inputOfPut
      (Direct.Reads.Path.checked (!fixed) pages (cfg.symm ▸ start.1) allowed).1
    rw [cfg] at legal
    exact inserted (typed (fun h => (types h).1) legal.1)
      (typed (fun h => (types h).2) legal.2.1) order start cfg top right pages allowed got write
  · intro h v t k sum start key top opened sample
    obtain ⟨seen, _, ⟨ps, sent, stack⟩, ⟨y, wrote⟩, all⟩ :=
      miss h v t k sum start key top opened sample
    let m := deleteMethod fixed c t k sum.toNat v.rows.length
    obtain ⟨inner, outer⟩ := wrappers.2 m.before m.before k absent key
    obtain ⟨⟨visit, ran⟩, replies⟩ := through (m := m)
      (stack := some (Frame.forwarded (!fixed) false c k absent t))
      (calls := fun y => [Driver.loaded c t.p t.image,
        Event.call Site.descendDelete (Driver.Args c t.p t.image k true) y])
      (replies sent stack) seen inner outer
    exact ⟨ps, sent, ⟨(visit, y), ran, wrote⟩,
      fun _ obs => ⟨replies _ obs.1, (all _ obs.2).2⟩⟩
  · intro h v j w g sum k u start key cfg top one allow sample legal room
    have done := erase h v j w g sum k start key cfg top one allow sample legal room
    -- The serialized-key client can use fixed-width encodings.
    -- Select the repair body from the running program's ABI.
    have pack := TreeFlow.Rebuild.packed pages PageLog.leafPlan BuilderSplit.leaf
    have repair := TreeFlow.Repair.law pages (PageLog.deleteWith pages) pack
      (TreeFlow.Lift.pack pages PageLog.branchPlan BuilderSplit.branch)
    have checked := (keep.2.2.2 j d (a.read x) h v u.t u.hs u.r u.rs u.ids sum.toNat
      _ _ start cfg top (small start) (Direct.Cuts.Path.checked legal).2
      (Direct.Cuts.installed room)).1
    have input : RemovePath.Inputs j.a.c d (a.read x) := cfg.symm ▸ start.1
    have ran := (Direct.Repair.ascend (!fixed) pages repair input checked.2.1).2
    exact deleted pages repair input key cfg one allow legal ran room
      (finishRoot order keep start cfg top one sample legal room sum _ _) done

end Update.Call
