-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TakePlan
import BitRun
import ReaderFrames
import MirEvidenceBuddyMir

namespace MVCC.TakeFrames
open TakePlan BitmapOps TypedCalls ReaderFrames MirEvidenceBuddyMir
open MergePlan (Region)

def path : Route → List Nat
  | .limit => [1]
  | .hit _ => [0, 1]
  | .miss => [0, 0, 1]
  | .split _ => [0, 0, 0, 0, 0]

structure CallAt where
  order : Nat
  worker : Call
  bitmap : Option Call

def expect (choices : List Nat) : Option Call → Prop
  | some t => Uses body_takeBit choices t
  | none => False

def probeCall (why : Route) (t : Option Call) :=
  match why with
  | .limit => t = none
  | .hit _ => expect [0] t
  | .miss | .split _ => expect [1] t

def check (v : TakePlan.Visit) (c : CallAt) :=
  c.order = v.order ∧ Uses body_take (path v.route) c.worker ∧ probeCall v.route c.bitmap

def stack : List TakePlan.Visit → List CallAt → Prop
  | [], [] => True
  | v :: vs, t :: ts => check v t ∧ stack vs ts
  | _, _ => False

structure Log where
  levels : Levels
  steps : List CallAt

def Bound (r : Region) (a : Grid) (z d : Nat) (log : Log) :=
  Input r a z log.levels ∧ stack (take r a z d log.levels).path log.steps

abbrev Answer := Grid × Option Nat

-- Site zero probes this bitmap. The actual Some arm copies
-- the index to set at site four and returns that same index.
abbrev bit := BitRun.bit

-- Evaluate the recursive result at the actual call site. The split
-- writes the right half to the bitmap and returns the left index.
def step (z d : Nat) (up : Option Answer) : MirView.Service Answer
  | (_, none), .call 7 _ [.input 1, .field _ 0] => up
  | (a, some i), .call 29 _ [.result 16, .field _ 1] =>
    some (BitmapOps.put a (Buddy.right z i d) false, some (i * 2))
  | state, _ => some state

def read (a : Grid) (z d : Nat) (levels : Levels) : Option Call → Option Answer
  | none => some (a, none)
  | some t => MirView.fold (bit z d levels) (a, none) t.events

def execute (a : Grid) (z : Nat) (levels : Levels) : List CallAt → Option Answer
  | [] => none
  | t :: ts => (read a z t.order levels t.bitmap).bind fun start =>
      MirView.fold (step z t.order (execute a z levels ts)) start t.worker.events

def Read (a : Grid) (z d : Nat) (levels : Levels) (v : Answer) : Option Call → Prop
  | none => v = (a, none)
  | some t => BitRun.Seen a z d levels t ∧ Completed t (bit z d levels) (a, none) v

inductive Actions (a : Grid) (z : Nat) (levels : Levels) : List CallAt → Option Answer → Prop where
  | nil : Actions a z levels [] none
  | cons {t : CallAt} {ts up start out} (rest : Actions a z levels ts up)
      (probe : Read a z t.order levels start t.bitmap)
      (worker : Completed t.worker (step z t.order up) start out) :
    Actions a z levels (t :: ts) (some out)

def Seen (r : Region) (a : Grid) (z d : Nat) (log : Log) :=
  let out := take r a z d log.levels
  TakePlan.Checked r a z d out ∧ Actions a z log.levels log.steps (some (out.grid, out.index)) ∧
    execute a z log.levels log.steps = some (out.grid, out.index)

def Law :=
  ∀ r a z d,
    (∀ levels, Input r a z levels →
      ∃ log, Bound r a z d log ∧ log.levels = levels) ∧
    ∀ log, Bound r a z d log → Seen r a z d log

end MVCC.TakeFrames
