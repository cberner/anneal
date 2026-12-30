-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EarlyCalls
import SweepRecords
import PublicDriver
import DurableRows
import SystemSplit

namespace MVCC.EarlyLive
open Reclaim Isolation PublicMap EarlyCalls
open GuardOps (State)

structure Input where
  offer : Draft Rows
  mode : Durability
  quick : Bool
  stack : Stack

def request (mode : Durability) : EarlyCalls.Stage → Outcome.Request
  | .directory => .directory mode
  | .record => .record
  | .prepare e => .preparation e

def Input.event (a : Input) (stage : EarlyCalls.Stage) : Driver.Input Rows :=
  .commit a.offer a.quick (request a.mode stage)

-- Before a durable sweep, successful stores cover the detached map.
-- On a store error the map must also contain the rejected entry.
def skipped (x : State) (e : ReturnCode.Early) (n : Nat) :=
  ∃ vs, QueueIndex.Matches x .deferred .data (DurableRows.vectors vs) ∧
    match e with
    | .data => n < vs.length
    | _ => n = vs.length

-- Durable turns come from the very map used by the sweep. Deferred
-- turns are checked against the state at extract_if in SystemSplit.
def stores (x : State) (e : ReturnCode.Early) (n : Nat) (a : SweepRecords.Stack) :=
  e.mode = .immediate → DurableRows.Bound x a.source a.data ∧ n = a.source.memory.length

def Progress (x : State) (s : ServiceOps.State) (e : ReturnCode.Early) (b : Flush)
    (n : Nat) :=
  match Driver.Loops.stage e with
  | .skipped => b.extracted = [] ∧ b.processed = [] ∧ skipped x e n
  | .failed => ∃ k a, SweepRecords.Bound x e.mode s (some k) b a ∧ stores x e n a
  | .finished => ∃ a, SweepRecords.Bound x e.mode s none b a ∧ stores x e n a

-- A failed directory flush leaves a prefix of private actions.
-- Recording the data queue and preparing the system tree follow
-- only a successful user flush. Check the completed scan prefix
-- against that same worker's failure site.
inductive WithScan (progress : State → ServiceOps.State → ReturnCode.Early → Flush → Nat → Prop)
    (f : File) (x : State) (s : ServiceOps.State) :
    Nat → Draft Rows → Durability → EarlyCalls.Stage → State → ServiceOps.State → Prop where
  | directory {w m j t}
      (live : x.active w) (mode : allowed x m) (closed : x.db.leak ≠ .openTable)
      (ops : MemoryOps.Run (api f).config x.work s.alloc j t) :
    WithScan progress f x s 0 w m .directory (discard x w (.before m) j.disk) { s with alloc := t }
  | record {w dir binding work alloc tracked j t}
      (user : WriteDirectory.Call f x w s dir binding work alloc tracked)
      (ops : ServiceOps.Run (api f).config
        (prepare (x.flushed w dir work) (Writers.finishData w dir work.ledger.members)
          (api f) (.normal .immediate) (fun _ _ => False))
        work (NativePrepare.shut alloc s) j t []) :
    WithScan progress f x s 0 (Writers.finishData w dir work.ledger.members) .immediate .record
      (discard (x.flushed w dir work) (Writers.finishData w dir work.ledger.members)
        (.before .immediate) j.disk) t
  | prepare {w dir binding work alloc tracked t turns} (b : Flush) (e : ReturnCode.Early)
      (user : WriteDirectory.Call f x w s dir binding work alloc tracked)
      (mode : allowed x e.mode)
      (stop : progress (x.flushed w dir work) (NativePrepare.shut alloc s) e b turns)
      (ops : SystemSplit.Early (api f) (x.flushed w dir work)
        (Writers.finishData w dir work.ledger.members) e b
        (NativePrepare.shut alloc s) t turns) :
    WithScan progress f x s turns (Writers.finishData w dir work.ledger.members) e.mode (.prepare e)
      (discardAfter (x.flushed w dir work) (Writers.finishData w dir work.ledger.members)
        (.before e.mode) b.finalWork.disk b.processed) t

abbrev Service := WithScan Progress

def Legal (f : File) (x : State) (s : ServiceOps.State) (a : Input)
    (y : State) (t : ServiceOps.State) :=
  ∃ stage, Service f x s a.stack.turns a.offer a.mode stage y t ∧
    Bound (ReturnCode.policy a.quick x.db.repair) x.restoredId.isSome stage a.stack

structure Derived (f : File) (x : State) (s : ServiceOps.State) (a : Input)
    (stage : EarlyCalls.Stage) (y : State) (t : ServiceOps.State) : Prop where
  service : Service f x s a.stack.turns a.offer a.mode stage y t
  calls : Seen (ReturnCode.policy a.quick x.db.repair) x.restoredId.isSome stage a.stack
  exit : (request a.mode stage).expected = .before a.mode
  header : y.db.header = x.db.header
  invalid : y.db.invalid = true
  step : PublicDriver.Invoke f x s (a.event stage) y t
  report : PublicDriver.Local f x (a.event stage) y
  replay : ∀ c, PublicDriver.Replay f x s [a.event stage] y t c c

def Law :=
  ∀ f x s a y t, PublicDriver.Ready f x s → Legal f x s a y t →
    ∃ stage, Derived f x s a stage y t ∧
      ∀ other, Bound (ReturnCode.policy a.quick x.db.repair) x.restoredId.isSome other a.stack →
        other = stage

end MVCC.EarlyLive
