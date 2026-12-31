-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FilterCloseSpec

namespace TableProgress.Filter
open Spec Point TableApi
open Dispatch (Data unit)
open TreeFlow (boolean)

-- The ordinal lets a stateful terminating callback change its answer
-- between invocations, including across opposite ends. Denials of reads
-- and actions are independent; neither is a supplied execution trace.
structure Policy where
  fixed : Bool
  accepts : Nat → Entry → Bool
  readFault : Nat → Option Data
  actionFault : Nat → Option Data
  reference : Entry → Data
  guards : Entry → Data
  -- External RangeMut operations return the updated loan even on error.
  inspected : Nat → Scan.Side → Data → Data
  acted : Nat → Scan.Side → Bool → Data → Data

def Context.peek (c : Context) (w : Policy) (n : Nat) (d : Scan.Side) :=
  { c with range := w.inspected n d c.range }

def Context.move (c : Context) (w : Policy) (n : Nat) (d : Scan.Side) (hit : Bool) :=
  { c with range := w.acted n d hit c.range }

inductive Exit where
  | found (e : Entry)
  | fault (e : Data)
  | exhausted

structure Turn where
  finishAt : Context
  events : Finish → List Event
  result : Exit
  remaining : List Entry
  tested : Nat

def Exit.reply (w : Policy) (f : Finish) : Exit → Data
  | .fault e => err e
  | .found e => ok (present (w.guards e))
  | .exhausted => f.error.elim (ok absent) err

def Exit.phase (f : Finish) : Exit → Phase
  | .exhausted => Phase.running.after f
  | _ => .running

def fromFront : Scan.Side → Bool
  | .front => true
  | .back => false

def inspect (c u : Context) (d : Scan.Side) (v : Data) : Event :=
  ⟨if fromFront d then .inspectNext else .inspectPrev, [c.range], returned v u.range⟩

def act (c u : Context) (d : Scan.Side) (hit : Bool) (v : Data) : Event :=
  let remove := if fromFront d then Service.harvestNext else .harvestPrev
  let skip := if fromFront d then Service.proceed else .retreat
  ⟨if hit then remove else skip, [c.range], returned v u.range⟩

def test (c : Context) (w : Policy) (hit : Bool) (x : Entry) : List Event :=
  let k := asValue w.fixed x.1
  let v := asValue w.fixed x.2
  [⟨.keyRef, [w.reference x], k⟩, ⟨.valueRef, [w.reference x], v⟩,
   ⟨.predicate, [c.predicate, .fields [k, v]], boolean hit⟩]

def inspectRow (c u : Context) (w : Policy) (d : Scan.Side) (hit : Bool) (x : Entry) :=
  inspect c u d (ok (present (w.reference x))) :: test u w hit x

def skipped (es : List Event) (t : Turn) : Turn :=
  ⟨t.finishAt, fun f => es ++ t.events f, t.result, t.remaining, t.tested + 1⟩

-- Only an unmatched entry and a successful advance take the back edge.
-- At the last row the iterator must still observe exhaustion and close.
def Trip (c : Context) (w : Policy) (d : Scan.Side) : Nat → List Entry → Turn
  | n, [] =>
    let u := c.peek w n d
    match w.readFault n with
    | some e => ⟨u, fun _ => [inspect c u d (err e)], .fault e, [], 0⟩
    | none => ⟨u, fun f => [inspect c u d (ok absent), closing u f .running], .exhausted, [], 0⟩
  | n, x :: xs =>
    let u := c.peek w n d
    match w.readFault n with
    | some e => ⟨u, fun _ => [inspect c u d (err e)], .fault e, x :: xs, 0⟩
    | none =>
      let hit := w.accepts n x
      let es := inspectRow c u w d hit x
      let v := u.move w n d hit
      match w.actionFault n with
      | some e => ⟨v, fun _ => es ++ [act u v d hit (err e)], .fault e, x :: xs, 1⟩
      | none =>
        if hit then
          ⟨v, fun _ => es ++ [act u v d true (ok (present (w.guards x)))], .found x, xs, 1⟩
        else skipped (es ++ [act u v d false (ok (.word 1))]) (Trip v w d (n + 1) xs)

def Bound (xs : List Entry) (t : Turn) :=
  t.tested ≤ xs.length ∧
    match t.result with
    | .found _ => t.remaining.length < xs.length ∧ t.remaining.length + t.tested = xs.length
    | .exhausted => t.remaining = [] ∧ t.tested = xs.length
    | .fault _ => t.remaining.length ≤ xs.length

def inner : Scan.Side → Method
  | .front => .extractStep
  | .back => .extractBack

def ScanCall (c : Context) (w : Policy) (d : Scan.Side) (f : Finish) (t : Turn) :=
  Writes (inner d) [c.self .running] (t.events f) (t.result.reply w f)
    (t.finishAt.view f (t.result.phase f))

def Call := ∀ c w d f n xs, let t := Trip c w d n xs
  Bound xs t ∧ ScanCall c w d f t

end TableProgress.Filter
