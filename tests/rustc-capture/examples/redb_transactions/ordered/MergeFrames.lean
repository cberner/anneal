-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RegionLimits
import ReaderFrames
import BuddyCode
import MirEvidenceBuddyMir

namespace MVCC.MergeFrames
open MergePlan BitmapOps BitmapPool TypedCalls ReaderFrames MirEvidenceBuddyMir

def path : Route → List Nat
  | .top => [1]
  | .outside => [0, 1]
  | .busy => [0, 0, 1]
  | .join => [0, 0, 0]

structure CallAt where
  page : M1.Page
  worker : Call
  sibling : Option Call
  parent : Option Call

def nested (b : MirView.Body) : Bool → Option Call → Prop
  | true, some t => Uses b [] t
  | false, none => True
  | _, _ => False

def check (v : MergePlan.Visit) (a : CallAt) :=
  a.page = v.block ∧ Uses body_give (path v.route) a.worker ∧
  nested body_buddy (match v.route with | .top => false | _ => true) a.sibling ∧
  nested body_parent (match v.route with | .join => true | _ => false) a.parent

def stack (test : MergePlan.Visit → CallAt → Prop) : List MergePlan.Visit → List CallAt → Prop
  | [], [] => True
  | v :: vs, c :: cs => test v c ∧ stack test vs cs
  | _, _ => False

structure Log where
  entry : Call
  steps : List CallAt

structure Bound (r : Region) (a : Grid) (p : M1.Page) (log : Log) : Prop where
  fits : RegionLimits.Valid r a p
  entry : Uses body_free [0] log.entry
  steps : stack check (MergePlan.free r a p).visits log.steps

-- Project the bit writes of this invocation. On a recursive call
-- hand the updated grid and the actual parent to the next record.
-- The caller then returns that callee's order without another edit.
inductive Reply where
  | start | clear | recurse (page : M1.Page)

abbrev Cursor := Grid × Reply

def step (p : M1.Page) : MirView.Service Cursor
  | (a, .start), .call 2 _ [.result 1, .input 2]
  | (a, .start), .call 12 _ [.result 4, .input 2] =>
    some (BitmapOps.put a p false, .clear)
  | (a, .start), .call 14 _ [.result 4, .result 5] =>
    some (BitmapOps.put a (Buddy.buddy p) true, .start)
  | (a, .start), .call 17 _ [.input 1, .result 15, .field _ 0] =>
    some (a, .recurse (Buddy.parent p))
  | s, _ => some s

def applied (v : MergePlan.Visit) (a : Grid) : Cursor :=
  match v.route with
  | .join => (BitmapOps.put a (Buddy.buddy v.block) true, .recurse (Buddy.parent v.block))
  | _ => (BitmapOps.put a v.block false, .clear)

def action (v : MergePlan.Visit) (t : CallAt) :=
  check v t ∧ ∀ a, Completed t.worker (step t.page) (a, .start) (applied v a)

def execute (a : Grid) (p : M1.Page) : List CallAt → Option (Grid × M1.Page)
  | [] => none
  | t :: ts =>
    (MirView.fold (step p) (a, .start) t.worker.events).bind fun out =>
      match out.2 with
      | .start => none
      | .clear => if ts.isEmpty then some (out.1, p) else none
      | .recurse q => execute out.1 q ts

structure Seen (r : Region) (a : Grid) (p : M1.Page) (log : Log) : Prop where
  entry : MirView.trace body_free [0] = some log.entry.events
  actions : stack action (MergePlan.free r a p).visits log.steps
  reply : execute a p log.steps =
    some ((MergePlan.free r a p).grid, (MergePlan.free r a p).block)

-- A service reports the geometry, call records, final leaf bits
-- and free list. Interpret the calls before using a bitmap release.
def Release (a : Grid) (n : Nat) (b : Grid) (xs : Pool) :=
  ∃ r log q, Bound r a (Pages.page n) log ∧
    execute a (Pages.page n) log.steps = some (b, q) ∧ Contents b xs

def Law :=
  (∀ r a p, RegionLimits.Valid r a p →
    (∃ log, Bound r a p log) ∧ ∀ log, Bound r a p log → Seen r a p log) ∧
  ∀ arena a n b xs, Release a n b xs → BitmapPool.Release arena a n b xs

end MVCC.MergeFrames
