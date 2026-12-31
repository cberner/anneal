-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FilterLoopSpec
import MultiFreeSpec
import TableApiEditSpec
import TableApiOpenSpec

namespace TableProgress.Filter
open Spec Point TableApi
open Dispatch (Data unit)

def iter : Scan.Side → Method
  | .front => .extractNext
  | .back => .extractNextBack

def exposed : Scan.Side → Method
  | .front => .publicNext
  | .back => .publicBack

def service : Scan.Side → Service
  | .front => .extractNext
  | .back => .extractNextBack

def Advance (c u : Context) (f : Finish) (d : Scan.Side) (p q : Phase) (es : List Event) (v : Data) :=
  let a := c.view f p
  let b := u.view f q
  Writes .advance [a, side d] es v b ∧ Writes (iter d) [a] es v b ∧
    ∀ tx, Writes (exposed d) [publicHandle a tx] [⟨service d, [a], returned v b⟩]
      v (publicHandle b tx)

def callback (c u : Context) (w : Policy) (d : Scan.Side) (f : Finish) (x : Exit) : Event :=
  ⟨.innerStep, [side d, c.self .running], returned (x.reply w f) (u.view f (x.phase f))⟩

def failure (c u : Context) (d : Scan.Side) (f : Finish) (p : Phase) (e : Data) (call : Event) :=
  Finalize u f p ∧ Latch u f p ∧
  Advance c u f d .running (.errored (p.after f).failed) [call, closing u f p] (present (err e))

def Step (c u : Context) (w : Policy) (d : Scan.Side) (f : Finish) (x : Exit) :=
  let call := callback c u w d f x
  match x with
  | .found e => Advance c u f d .running .running [call] (present (ok (w.guards e)))
  | .fault e => failure c u d f .running e call
  | .exhausted => Finalize u f .running ∧
    match f.error with
    | none => Advance c u f d .running (Phase.running.after f) [call] absent
    | some e => failure c u d f (Phase.running.after f) e call

def nextPhase (f : Finish) : Exit → Phase
  | .found _ => .running
  | .fault _ => .errored (Phase.running.after f).failed
  | .exhausted => if f.error.isSome then .errored true else .closed f.poisoned

def orient : Scan.Side → List Entry → List Entry
  | .front, xs => xs
  | .back, xs => xs.reverse

-- Charge skipped rows and successful removals to the same sequence.
-- Reversing direction sees only the surviving, untested interval. A
-- caller can stop after any prefix, including before its first next().
def Session (w : Policy) (f : Finish) :
    List Scan.Side → Context → Phase → Nat → List Entry → Prop
  | [], c, p, _, _ => Finalize c f p
  | d :: ds, c, .running, n, xs =>
    let rows := orient d xs
    let t := Trip c w d n rows
    Bound rows t ∧ ScanCall c w d f t ∧ Step c t.finishAt w d f t.result ∧
      Session w f ds t.finishAt (nextPhase f t.result) (n + t.tested) (orient d t.remaining)
  | d :: ds, c, .closed b, n, xs =>
    Advance c c f d (.closed b) (.closed b) [] absent ∧ Session w f ds c (.closed b) n xs
  | d :: ds, c, .errored b, n, xs =>
    Advance c c f d (.errored b) (.errored b) [] (present (err previous)) ∧
      Session w f ds c (.errored b) n xs

def pool (cfg : Config) : Multi.Pool :=
  ⟨[], .fields [.token 8], TreeFlow.tracking, PlanDelete.allocator cfg⟩

def begin (cfg : Config) (root pred : Data) (lo hi : Bytes) : Context :=
  ⟨.fields [Multi.tree (pool cfg) root, .tagged 0 [.tagged 0 [.bytes lo]],
    .tagged 0 [.tagged 1 [.bytes hi]], absent, .word 0], pred⟩

def opens (cfg : Config) : List Event :=
  let p := pool cfg
  [⟨.cloneTx, [p.list], p.list⟩, ⟨.cloneTx, [p.tracker], p.tracker⟩,
   ⟨.cloneAllocator, [p.allocator], p.allocator⟩, ⟨.makePath, [], .vector []⟩]

def Open (w : Policy) (cfg : Config) (root pred : Data) (x y : Key w.fixed) :=
  let c := begin cfg root pred (bytes w.fixed x) (bytes w.fixed y)
  ∀ name, Run .extract [writeTable name cfg root, .fields [value w.fixed x, value w.fixed y], pred]
    (opens cfg) (ok (publicHandle (c.self .running) (some (.token 4))))

-- Extraction uses the RangeMut contract: peek sees the next remaining
-- row, skip advances once, and deletion of that settled row returns its
-- guards. The mutable map and guard ownership invariant is separate.
def Law := Call ∧ (∀ c f p, Finalize c f p ∧ Latch c f p) ∧
  ∀ w cfg root pred x y, Open w cfg root pred x y ∧
    ∀ cmp t f ds,
      let lo := bytes w.fixed x
      let hi := bytes w.fixed y
      Session w f ds (begin cfg root pred lo hi) .running 0
        (Scan.selectedRows cmp (.included lo) (.excluded hi) t)

end TableProgress.Filter
