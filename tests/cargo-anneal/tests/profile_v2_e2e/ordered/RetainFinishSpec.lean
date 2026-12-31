-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RetainLoopSpec
import FilterClientSpec
import FlushSeekSpec

namespace TableProgress.Keep
open Spec Point TableApi
open Dispatch (Data unit init)
open TreeFlow (boolean)
open Filter (answer previous returned)

def Cleanup (a : Flush.Owner) (r : Pending) :=
  let v := (r.owner a).editor r.state
  Writes .finishRemovals [v] (r.events a) (answer r.endResult)
    ((r.after.owner a).editor r.after.state) ∧
  Run .editPoisoned [v] [] (boolean r.poisoned)

-- Unroll a short acyclic frame, retaining the write through the
-- poisoned out parameter. Neither a pause nor an abort suffices.
def Output (m : Method) (vs : List Data) (es : List Event) (v : Data) (slot : Nat) (b : Bool)
    (tree : Data) (freed : Option (List Data)) : Prop :=
  vs.length = Mir.arity m ∧
  ∃ r, part m (Mir.code m).length 0 (init vs) ⟨es.map Event.result, []⟩ =
    some (.exit v r ⟨[], es.reverse⟩) ∧ r slot = some (boolean b) ∧
      r 1 = some tree ∧ match freed with
      | some pages => r 5 = some (.vector pages)
      | none => True

-- The helper retries exactly on error. A failed final call may have
-- poisoned the cursor, in which case the retry only reports PreviousIo.
-- A read or predicate-side fault instead retries at the interrupted loan.
def Result.finalState (r : Result) := if r.error.isSome then r.post.after else r.post

def Result.more (r : Result) (a : Flush.Owner) : List Event :=
  let check := Event.mk .editPoisoned [(r.finalState.owner a).editor r.finalState.state] (boolean r.finalState.poisoned)
  if r.error.isSome then [finish a r.post, check] else [check]

def Retry (a : Flush.Owner) (r : Result) :=
  Cleanup a r.pending ∧ Cleanup a r.post ∧
  Run .editPoisoned [(r.finalState.owner a).editor r.finalState.state] [] (boolean r.finalState.poisoned)

def inputs (cfg : Config) (root pred : Data) (lo hi : Endpoint Bytes) :=
  [Update.account cfg root, input false lo, input false hi, pred, .vector [], .word 0]

def Helper (cfg : Config) (p : Plan) (lo : Endpoint Bytes) (rows : List Entry)
    (pos fault : Option Data) :=
  let a := p.owner
  let r := process p lo rows pos fault
  let vs := [a.root, a.pool.allocator, Data.vector [], a.pool.tracker]
  let cur := p.atState (p.clean none)
  let start := Event.mk .newMut vs cur
  let run := Event.mk .retainScan (args p lo) (returned (answer r.error) (p.atState r.post))
  Run .startMut vs [] cur ∧ Scan p lo rows pos fault ∧ Retry a r ∧
    Output .keepHelper (inputs cfg a.root p.predicate lo p.hi)
      (start :: run :: r.more a) (answer r.error) 6 r.finalState.poisoned
      (Update.account cfg r.finalState.loans.now.root) (some r.finalState.loans.now.pages)

def boundArgs (cfg : Config) (root pred : Data) (lo hi : Endpoint Bytes) :=
  [Update.account cfg root, pred, input false lo, input false hi, .word 0]

def empty (lo hi : Endpoint Bytes) : Event :=
  ⟨.boundsEmpty, [input false lo, input false hi], .word 1⟩

-- The vector is local to retain_in_bounds. The helper borrows that
-- vector and the account; merge consumes exactly the returned queue.
def collect (cfg : Config) (root pred : Data) (lo hi : Endpoint Bytes) (v : Data)
    (lost : Bool) (u : Flush.Install) : List Event :=
  let queue := Data.vector u.pages
  let out := Data.fields [v, boolean lost, Update.account cfg u.root, queue]
  [⟨.boundsEmpty, [input false lo, input false hi], .word 0⟩, ⟨.makePath, [], .vector []⟩,
   ⟨.keepHelper, inputs cfg root pred lo hi, out⟩, ⟨.merge, [.fields [.token 8], queue], unit⟩]

def publicEvents (cfg : Config) (root pred : Data) (lo hi : Endpoint Bytes)
    (v : Data) (lost : Bool) (next : Data) : List Event :=
  [⟨.arm, [.token 4], unit⟩,
   ⟨.keepBounds, boundArgs cfg root pred lo hi, .fields [v, boolean lost, Update.account cfg next]⟩,
   ⟨.disarm, [unit], unit⟩] ++ Filter.poison (some (.token 4)) lost

def Forward (cfg : Config) (root pred : Data) (lo hi : Endpoint Bytes)
    (es : List Event) (v : Data) (lost : Bool) (next : Data) :=
  let out := publicEvents cfg root pred lo hi v lost next
  Output .keepBounds (boundArgs cfg root pred lo hi) es v 5 lost (Update.account cfg next) none ∧
    ∀ name, let t := writeTable name cfg root
            let u := writeTable name cfg next
            Writes .retainBounds [t, input false lo, input false hi, pred] out v u ∧
            (lo = .unbounded → hi = .unbounded → Writes .retain [t, pred] out v u) ∧
            ∀ fixed (x y : Key fixed), lo = .included (bytes fixed x) →
              hi = .excluded (bytes fixed y) →
              Writes .retainIn [t, .fields [value fixed x, value fixed y], pred] out v u

def Body (cfg : Config) (root pred : Data) (lo hi : Endpoint Bytes) (w : Filter.Policy)
    (cmp : Compare) (m : Motion) (rows : List Entry) (pos fault : Option Data) :=
  let a : Flush.Owner := ⟨Filter.pool cfg, root⟩
  let p := Plan.mk a pred w cmp hi m
  let r := process p lo rows pos fault
  let v := answer r.error
  let b := r.finalState.poisoned
  let u := r.finalState.loans.now
  Helper cfg p lo rows pos fault ∧
    Forward cfg root pred lo hi (collect cfg root pred lo hi v b u) v b u.root

-- The suffix charged to the predicate starts at the gap actually reached
-- by the seek. A denied page cannot leave a stale position in the loan.
def Landing (s : Scan.World) (h : Nat) (t : View) (lo : Endpoint Bytes) (x : Scan.Focus)
    (pos e : Option Data) :=
  let rest := t.rows.dropWhile (fun k => earlier s.cmp k (lower lo))
  (∃ l, t.rows = l ++ rest ∧ Scan.Cut s.cmp (lower lo) l rest ∧
    Scan.AtGap s.cfg s.store h t x l rest) ∧
  match e with
  | some _ => pos = none
  | none => ∃ page, s.store x.tip.page = some page ∧ pos = some (Pop.atLeaf (Flush.located x page))

-- A valid nonempty input determines its own seek, the bytes of the
-- selected leaf (if any), and the suffix charged to the scan. The
-- constructor and all forwarding calls report the actual scan error.
def Guarded := ∀ (s : Scan.World) h t, KeyOrder s.cfg s.cmp →
  Scan.Routing s.cfg s.cmp s.search → WellFormedTree s.cfg s.store h t →
  t.rows.length < 2 ^ 64 → ∀ sum fault lo hi, Scan.LegalGap s.cfg (lower lo) →
  let root := Flush.rootAt t sum
  let pool := Filter.pool s.cfg
  ∃ z x es, ∃ pos e : Option Data,
    Flush.Refocus s pool h t sum (lower lo) fault z ∧
    Flush.Reached s pool t sum (lower lo) fault x z ∧ z.result = answer e ∧
    Flush.Seek pool root (lower lo) es (answer e) (pos.elim absent present) ∧
    Landing s h t lo x pos e ∧ ∀ pred w m, Body s.cfg root pred lo hi w s.cmp m t.rows pos e

-- Empty root and empty bounds short-circuit before any read. Otherwise
-- use the same call result, the same error (even if retry fails too),
-- and the same poison bit at each successive return to the client.
def Law := LoopLaw ∧ (∀ a r, Cleanup a r) ∧ Guarded ∧
  ∀ cfg pred lo hi,
    Forward cfg absent pred lo hi [] (ok unit) false absent ∧
    ∀ h, let root := present h
         Forward cfg root pred lo hi [empty lo hi] (ok unit) false root ∧
         ∀ w cmp m rows pos fault, Body cfg root pred lo hi w cmp m rows pos fault

end TableProgress.Keep
