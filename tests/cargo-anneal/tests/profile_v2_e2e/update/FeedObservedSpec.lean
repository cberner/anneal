-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FeedProgressSpec
import ReachNextSpec

namespace Update.Feed
open Spec Dispatch TreeFlow TreeFlow.Grow TreeEdit PageLog
open Direct.Primitive (Returns)

-- Supply the original tree, the operation and the service inputs.
-- The path, the checks on the search and the frame stack are outputs.
-- Call.Inserted runs the stack on visit.reply :: visit.children and
-- decodes the backend requests from that very visit. The worker reply,
-- request prefix, installed header and previous value are conclusions.
def Adds (fixed : Bool) (c : Config) (cmp : Compare) (pick : Separator)
    (b : Direct.Instance) (post : Post) :=
  ∀ (σ : Type) (a : Direct.Backend σ) x d, a.Contract c → a.Tracks x d →
    ∀ h v (f : Supply) sum k value,
      Starts c d (a.read x) h v → Reach.Limits d v → Input c k value →
      reserveInsert f pick d (a.read x) c cmp h v.root sum k value →
      ∃ w g, Returns (Direct.Primitive.insert (f.input c cmp) pick d (a.read x)
        c h v.root sum k value) (w, g) ∧
        w.up.a.c = c ∧ w.up.a.p = v.root ∧ w.up.a.sum = sum ∧
        w.up.a.k = k ∧ w.up.a.v = value ∧
        Reach.Ready c d (a.read x) (w.up.rs ++ (w.up.install g).2)
          (some (w.up.install g).1) ∧
        Call.Inserted a fixed b c post x d h v w g

-- On a hit, Call.Deleted takes the recursive returns, repair writes and
-- finishing calls from a single invocation. Read the guard in the held
-- image and check the final map in the state after the recorded release.
def Removes (fixed : Bool) (c : Config) (cmp : Compare) (pick : Separator)
    (b : Direct.Instance) (post : Post) :=
  ∀ (σ : Type) (a : Direct.Backend σ) x d, a.Contract c → a.Tracks x d →
    ∀ h v (f : Supply) k (sum : BitVec 128),
      Starts c d (a.read x) h v → Point.typed fixed k → Reach.Limits d v →
      lookup k v.rows ≠ none →
      reserveDelete f pick d (a.read x) c cmp h v.root k →
      ∃ j w g, Returns (Direct.Primitive.delete (f.input c cmp) pick d (a.read x)
        c h v.root k true) (j, w, g) ∧
        (w.up j).t.p = v.root ∧
        Reach.Ready c d (a.read x)
          (((w.up j).rs ++ (Direct.Cuts.install g (w.up j).r).2) ++ j.pending)
          (Direct.Cuts.install g (w.up j).r).1 ∧
        Call.Deleted a fixed b c pick post x d h v k sum j w g

-- A miss requires no reservation. Lookup partitions the two deletion
-- cases without any assumption about the position returned by a probe.
def Absent (fixed : Bool) (c : Config) (cmp : Compare)
    (b : Direct.Instance) (post : Post) :=
  ∀ (σ : Type) (a : Direct.Backend σ) x d, a.Contract c → a.Tracks x d →
    ∀ h v (f : Supply) k (sum : BitVec 128),
      Starts c d (a.read x) h v → Point.typed fixed k → lookup k v.rows = none →
      ∃ t, Returns (Direct.Primitive.miss (f.input c cmp) d (a.read x)
        c h v.root k) t ∧ t.p = v.root ∧
        Call.Missed a fixed b c post x h v k sum t

def Observed (fixed : Bool) (c : Config) (cmp : Compare) (pick : Separator)
    (ins del : Direct.Instance) (post : Post) :=
  Adds fixed c cmp pick ins post ∧ Removes fixed c cmp pick del post ∧
    Absent fixed c cmp del post

end Update.Feed
