-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LowestExtent
import LowestLoop
import TakeFrames
import MergeFrames

namespace MVCC.LowestFrames
open MergePlan (Region)
open BitmapOps
open LowestPlan (Race Turn)
open LowestLoop (moves)

-- Give back the losing block by calling free_inner directly. There
-- is no public free wrapper or change to the transaction tracker.
structure Round where
  claim : TakeFrames.Log
  give : List MergeFrames.CallAt

def grid (r : Region) (z : Nat) (t : Turn) :=
  (TakePlan.take r t.before z t.order t.levels).grid

def returned (r : Region) (a : Grid) (p : M1.Page) (ts : List MergeFrames.CallAt) :=
  RegionLimits.Valid r a p ∧ MergeFrames.stack MergeFrames.check
    (MergePlan.free r a p).visits ts

def check (r : Region) (z : Nat) (t : Turn) (c : Round) :=
  c.claim.levels = t.levels ∧ TakeFrames.Bound r t.before z t.order c.claim ∧
    match t.loser with
    | none => c.give = []
    | some p => returned r (grid r z t) p c.give

def release (r : Region) (a : Grid) (p : M1.Page) (ts : List MergeFrames.CallAt) :=
  let out := MergePlan.free r a p
  MergeFrames.stack MergeFrames.action out.visits ts ∧
    MergeFrames.execute a p ts = some (out.grid, out.block)

def action (r : Region) (z : Nat) (t : Turn) (c : Round) :=
  c.claim.levels = t.levels ∧ TakeFrames.Seen r t.before z t.order c.claim ∧
    match t.loser with
    | none => c.give = []
    | some p => release r (grid r z t) p c.give

def rounds (test : Turn → Round → Prop) : List Turn → List Round → Prop
  | [], [] => True
  | t :: ts, c :: cs => test t c ∧ rounds test ts cs
  | _, _ => False

structure Log where
  main : TypedCalls.Call
  trials : List Round

def Bound (r : Region) (z : Nat) (ts : List Turn) (n : Nat) (log : Log) :=
  LowestLoop.Bound (moves ts) n log.main ∧ rounds (check r z) ts log.trials

-- After the last comparison, site 43 clears the right buddy at
-- each split. Start this projection with the retained block and
-- the grid from the comparison phase.
def step : MirView.Service (Grid × M1.Page)
  | s, .call 43 _ [.result 30, .field _ 1] =>
    match s.2 with
    | ⟨z, i, d+1⟩ =>
      some (BitmapOps.put s.1 (Buddy.right z i d) false, Buddy.left z i d)
    | _ => none
  | s, _ => some s

structure Seen (r : Region) (a : Grid) (ts : List Turn) (b : Grid) (best : M1.Page)
    (c : Grid) (p : M1.Page) (log : Log) : Prop where
  controller : LowestLoop.Seen (moves ts) (best.order - p.order) log.main
  trials : rounds (action r p.region) ts log.trials
  split : ReaderFrames.Completed log.main step (b, best) (c, p)
  minimum : ∀ x, LowestExtent.Available a p.region p.order x ↔ p.start ≤ x
  allocation : Reservation.Pick a true p c
  valid : RegionLimits.Valid r c p

def Law :=
  ∀ r a (p best : M1.Page) b ts c,
    Race r a p.region p.order r.top best b ts → Reservation.Split b best c p →
    (∃ log, Bound r p.region ts (best.order - p.order) log) ∧
    ∀ log, Bound r p.region ts (best.order - p.order) log →
      Seen r a ts b best c p log

end MVCC.LowestFrames
