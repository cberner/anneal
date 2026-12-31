-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ParkChainSpec
import FilterClientSpec

namespace TableProgress.Park
open Spec Point TableApi
open Dispatch (Data)
open Filter (Context Policy Trip orient)

variable {c : Config}

def Supported (a : Flush.Owner) (w : Devices c) (v : Data) :=
  ∃ (u : Flush.Install) (s : Facing c), Readable w.read u.root ∧ v = s.view (u.apply a) .front

-- The RangeMut service contract is closed under returning loans,
-- including a poisoned range. It supplies no execution of the caller,
-- no closing reply and no bound on the number of predicate calls.
structure Coherent (a : Flush.Owner) (w : Devices c) (p : Policy) : Prop where
  initial : Readable w.read a.root
  peek : ∀ n d v, Supported a w v → Supported a w (p.inspected n d v)
  move : ∀ n d b v, Supported a w v → Supported a w (p.acted n d b v)

-- Stop at the first close, whether requested by the caller, reached
-- by exhaustion, or forced by latching an error. Later calls see the
-- closed or errored state. The result is independent of both flushes.
def terminal (p : Policy) : List Scan.Side → Context → Nat → List Spec.Entry → Context × Nat
  | [], u, n, _ => (u, n)
  | d :: ds, u, n, xs =>
    let t := Trip u p d n (orient d xs)
    match t.result with
    | .found _ => terminal p ds t.finishAt (n + t.tested) (orient d t.remaining)
    | _ => (t.finishAt, n + t.tested)

def Consumer (a : Flush.Owner) (w : Devices c) (p : Policy) (ds : List Scan.Side)
    (u : Context) (xs : List Spec.Entry) :=
  let endOf := terminal p ds u 0 xs
  let v := endOf.1
  endOf.2 ≤ xs.length ∧
  ∃ (loan : Flush.Install) (s mid last : Facing c) (b z : Flush.Owner) (x y : Effect),
    let f : Filter.Finish := ⟨x.error, y.error, last.lost, x.after, y.after⟩
    Filter.Session p f ds u .running 0 xs ∧
    v.range = s.view (loan.apply a) .front ∧ Readable w.read loan.root ∧
    Settles w .flushEnd v.range .front x ∧ x.after = mid.view b .front ∧
    Settles w .flushEnd x.after .back y ∧ y.after = last.view z .back ∧
    Readable w.read b.root ∧ Readable w.read z.root ∧ f.events v = calls v.range x y ∧
    Run .rangePoisoned [y.after] [] (TreeFlow.boolean last.lost) ∧
    Close v.range x y ∧ Filter.Finalize v f .running

def Extraction := ∀ (cfg : Config) (root pred : Data) (w : Devices cfg) (p : Policy),
  let a : Flush.Owner := ⟨Filter.pool cfg, root⟩
  Coherent a w p → ∀ x y, Filter.Open p cfg root pred x y ∧
    ∀ cmp t ds,
      let lo := bytes p.fixed x
      let hi := bytes p.fixed y
      Consumer a w p ds (Filter.begin cfg root pred lo hi)
        (Scan.selectedRows cmp (.included lo) (.excluded hi) t)

end TableProgress.Park
