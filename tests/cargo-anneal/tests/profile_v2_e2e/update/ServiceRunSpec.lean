-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ServiceDeleteSpec
import PublicRunSpec
import FeedObservedSpec

namespace Update
open Spec Dispatch TreeFlow TreeFlow.Grow TreeEdit PageLog

namespace Service

-- The caller supplies a nested execution consisting of raw probes,
-- ownership answers, grants and local callback results. It need
-- not supply a legal path, a chosen repair, agreement with lookup,
-- a list of admissible updates or a proof of successful publication.
def Inserts (fixed : Bool) (c : Config) (cmp : Compare) (pick : Separator)
    (b : Direct.Instance) (post : Post) :=
  ∀ (σ : Type) (a : Direct.Backend σ) x d, a.Contract c → a.Tracks x d →
    ∀ h v (u : Direct.Reads.Up) t base q rs,
      Starts c d (a.read x) h v → u.a.c = c → u.a.p = v.root → u.right = true →
      Insertion cmp pick d (a.read x) u t base →
      splitRoot c d u (fun p writes => p = q ∧ writes = rs) →
      let old := if t.found then some t.kv.2 else none
      let n := v.rows.length
      lookup u.a.k v.rows = old ∧
      Path fixed c cmp d (a.read x) u.a.k old (Replacement c u.a.k u.a.v)
        u.a.p u.ids ∧
      Guard.ReceivedAt fixed b d (a.read x) u t base q n old ∧
      (∃ (w : Direct.Reads.Path) (g : Rebuild.Grant),
        w.up = u ∧ w.tip = t ∧ w.base.2 = base ∧
        u.install g = (q, rs) ∧ Call.Inserted a fixed b c post x d h v w g) ∧
      Direct.Written a c x d (u.rs ++ rs) fun db =>
        post (a.read x) h (some v) u.a.k (some u.a.v) old db (some q)
          (u.r.length n)

def Deletes (fixed : Bool) (c : Config) (cmp : Compare) (pick : Separator)
    (b : Direct.Instance) (post : Post) :=
  ∀ (σ : Type) (a : Direct.Backend σ) x d, a.Contract c → a.Tracks x d →
    ∀ h v k sum j (u : Direct.Cuts.Up) q rs,
      Starts c d (a.read x) h v → Point.typed fixed k → u.t.p = v.root →
      Deletion cmp pick d (a.read x) c k j u →
      collapse c (final d u.rs) u.r (fun p writes => p = q ∧ writes = rs) →
      let n := v.rows.length
      let start := present (header u.t.p sum.toNat n)
      let cell := RemovePath.endRoot (n - 1) q
      (∃ g : Rebuild.Grant, Direct.Cuts.Space c (final d u.rs) g u.r ∧
        Direct.Cuts.install g u.r = (q, rs) ∧
        (∃ w : Direct.Cuts.Path, w.up j = u ∧
          Call.Deleted a fixed b c pick post x d h v k sum j w g) ∧
        ∀ after, Direct.Replay.Stored (!fixed) c (n - 1) u.r g.p start after ↔
          after = cell) ∧
      Finished a fixed c b post x d h v k sum j u q rs

-- Controllers applies also to creation, an absent tree and a miss.
-- Their service replies already occur directly in RunsInsert and
-- RunsDelete, without a recursive update path or root reservation.
def Cover (fixed : Bool) (c : Config) (cmp : Compare) (pick : Separator)
    (ins del : Direct.Instance) (post : Post) :=
  Public.Controllers fixed c ∧ Inserts fixed c cmp pick ins post ∧
    Deletes fixed c cmp pick del post

end Service

def Runs (fixed : Bool) (c : Config) (cmp : Compare) (pick : Separator)
    (ins del : Direct.Instance) (post : Post) :=
  ((ProbeLaw c cmp ∧ Call.Coverage fixed c cmp pick ins del post) ∧
    (Service.Cover fixed c cmp pick ins del post ∧
      Feed.Verified fixed c cmp pick ins del post ∧
      Feed.Observed fixed c cmp pick ins del post)) ∧
    RunsInsert fixed c cmp pick ins post ∧ RunsDelete fixed c cmp pick del post

-- Keep the continuation explicit so clients can reopen the exact
-- observed backend state without inspecting a physical plan.
def Executes (fixed : Bool) (c : Config) (cmp : Compare) (pick : Separator)
    (ins del : Direct.Instance) :=
  ∀ post : Post, (∀ s h t k new old db root n,
    Output fixed c cmp s h t k new old db root n → post s h t k new old db root n) →
    Runs fixed c cmp pick ins del post

def Native : Prop :=
  (∀ c, Executes true (Direct.words c) compareWords (fun a _ => a)
    Direct.Calls.insertWord Direct.Calls.deleteWord) ∧
  ∀ c, Executes false (Direct.slices c) compareBytes (byteSeparator none)
    Direct.Calls.insertBytes Direct.Calls.deleteBytes

end Update
