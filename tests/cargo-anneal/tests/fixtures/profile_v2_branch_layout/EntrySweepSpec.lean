-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryPruneSpec

namespace Direct.Repair
open Spec Dispatch TreeFlow TreeFlow.Repair TreeFlow.RemovePath
open PageLog PlanDelete BuilderBudget

def readNode (p : Parent) (i : Nat) :=
  [slot p.a i (p.number i), sum p.a i]

def following (p : Parent) (i : Nat) :=
  count p.a :: if i < p.n - 1 then copyKey p i (p.key i) else []

def unchanged (p : Parent) (i : Nat) :=
  readNode p i ++ Publish.push (p.node i) :: following p i

def span (p : Parent) (i : Nat) : Nat → List Event
  | 0 => []
  | n + 1 => unchanged p i ++ span p (i + 1) n

-- A pending leaf owns a snapshot of the original bytes in addition
-- to the borrowed sibling page. Release that snapshot only after
-- finishing the new parent and releasing the sibling.
def release (b : Bool) (m : Merge) (out : Data) :=
  let snapshot := match m.job with
    | .leaf bs .. => [Event.call 20 [.bytes bs] unit]
    | _ => []
  finish m.p out ++ [Event.call (Path.number b) [m.peer] (num m.q),
    Path.release m.q m.page, close m.p.c m.q] ++ snapshot ++ retire m.p

-- The branch builder is open across this loop. At the sibling index
-- the inner builder borrows the tracker. Split the trace at that call.
-- Skip the old child whether it precedes or follows its sibling.
def first (p : Parent) := span p 0 p.low ++ readNode p p.neighbor
def last (b : Bool) (m : Merge) (out : Data) :=
  following m.p m.p.high ++ (span m.p (m.p.high + 1) m.p.beyond ++ release b m out)

def combine (b : Bool) (m : Merge) (out : Data) (es : List Event) :=
  Resume.borrow (repair b)
    (Resume.returned (repair b) (es ++ last b m out) (success out))

def Sweep (b : Bool) (m : Merge) (out : Data) (header es : List Event) :=
  Started b m.p m.job.input
    (Resume.untilCall (repair b) (header ++ first m.p) (combine b m out es))

end Direct.Repair
