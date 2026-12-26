-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PruneStartSpec

namespace TreeFlow.Prune
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow BuilderBudget RemovePath
open Window (Work Band)
open Splice (Arm)
open Rebuild (Grant)
open Cascade (Held Protect)

-- The frames use the same child repair operation as an individual
-- erase. The initial parent keeps its page number reserved until
-- after the root write, even if the first result is empty.
inductive Plan (w : Work) (d : Directory) (s : Store) :
    Page → List Driver.Hop → Reply → List Request → List Page → Prop where
  | start {r rs} (made : Start w d r rs) :
    Plan w d s w.p.parent [] r rs w.retire
  | step (a : Parent) {p hs r rs ids u ts ps}
      (config : a.c = w.c) (openPage : Frame a d s p ids)
      (lower : Plan w d s p hs r rs ids)
      (action : Action a p d s (final d rs) r u ts ps) :
    Plan w d s a.parent (hs ++ [save a u]) u (rs ++ ts) (ids ++ ps)

inductive Walk (w : Work) (d : Directory) (s : Store) :
    Page → List Driver.Hop → Reply → List Request → List Page → Prop where
  | start {r rs} (called : Initial w d s r rs) :
    Walk w d s w.p.parent [] r rs w.retire
  | step (a : Parent) {p hs r rs ids u ts ps db}
      (config : a.c = w.c) (openPage : Frame a d s p ids)
      (lower : Walk w d s p hs r rs ids)
      (ran : PageLog.execute a.c s rs = some db)
      (current : Current a d s (final d rs) db p)
      (upper : Repaired a (final d rs) db r u ts ps) :
    Walk w d s a.parent (hs ++ [save a u]) u (rs ++ ts) (ids ++ ps)

def Done (w : Work) (d : Directory) (s : Store) (p : Page) (hs : List Driver.Hop)
    (r : Reply) (rs : List Request) (ids : List Page) :=
  Walk w d s p hs r rs ids ∧ Verified w.c d s rs ∧ Protect d rs ids ∧
    Safe w (final d rs) hs r ∧
    (∀ q, q ∈ w.retire → q ∈ ids ∧ Held d q ∧ Untouched rs q) ∧
    w.retire.Nodup ∧ (w.nodes = [] → w.removed = w.all.length) ∧
    Count d p w.count ∧
    ∃ first, w.Executed first ∧ Driver.top hs first = r.arg

def WalkLaw : Prop :=
  ∀ w d s p hs r rs ids, Source w d s → Plan w d s p hs r rs ids →
    Done w d s p hs r rs ids

end TreeFlow.Prune

namespace TreeFlow.Prune
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow BuilderBudget RemovePath
open Window (Work Band)
open Splice (Arm)
open Rebuild (Grant)
open Cascade (Held Protect)

-- The old branch and leaves stay reserved until the new root has
-- been installed. Check readability in the directory after release.
def Law : Prop :=
  ∀ w d s r rs ids root ts, Source w d s →
    Plan w d s w.root w.above r rs ids → Install w.c (final d rs) r root ts →
    let writes := rs ++ (ts ++ releases w.retire)
    Done w d s w.root w.above r rs ids ∧ w.removed ≤ w.count ∧
    (∃ es, Finish.Write w.c r.arg (w.count - w.removed) es
      (endRoot (w.count - w.removed) root)) ∧
    Verified w.c d s writes ∧ Protect d writes ids ∧
    AtRoot (final d writes) (w.count - w.removed) root

end TreeFlow.Prune
