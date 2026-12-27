-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Dispatch

namespace MVCC.Isolation.Driver
open Reclaim

-- Commit and cancellation inputs supply service replies. Both derive
-- the End. Invoke rejects a client event that ends a writer directly.
inductive Input (M : Type) where
  | client (e : Event M)
  | commit (w : Draft M) (quick : Bool) (services : Outcome.Request)
  | cancel (w : Draft M) (input : Cancellation.Input)

variable {M : Type}

def Input.event : Input M → Event M
  | .client e => e
  | .commit w _ services => .finish w services.expected
  | .cancel w input => .finish w input.expected

def ordinary : Event M → Prop
  | .finish _ _ => False
  | _ => True

inductive Invoke (a : Api M) (x : World M) : Input M → World M → Prop where
  | client {e y} (op : Step a x e y) (localOp : ordinary e) : Invoke a x (.client e) y
  | commit {w quick services y} (op : Commit a x w quick services y) :
      Invoke a x (.commit w quick services) y
  | cancel {w input y} (op : Cancel a x w input y) :
      Invoke a x (.cancel w input) y

inductive Run (a : Api M) (x : World M) : List (Input M) → World M → Prop where
  | nil : Run a x [] x
  | snoc {xs y i z} (start : Run a x xs y) (step : Invoke a y i z) :
      Run a x (xs ++ [i]) z

-- The epilogue computes the successor before consulting the tracker.
-- Even an empty scan or a failed extraction executes TransactionId::next.
def Response (inc : Increment) (a : Api M) (x y : World M) : Input M → Prop
  | .client e => ordinary e
  | .cancel w r => Cancellation.Matches x.db y.db w r.expected r
  | .commit w quick req =>
    Effects x y w quick req ∧ Intermediate a x y w quick req ∧
      ∀ cfg sweep, req = .write cfg sweep →
        inc w.version.user.id (w.version.user.id + 1)

def Law (inc : Increment) :=
  (PreLaw ∧ ScanLaw ∧ Loops.Law) ∧ PostLaw ∧ DispatchLaw ∧
  ∀ M (a : Api M) x xs y, Laws a → Valid a x → Run a x xs y →
    let es := xs.map Input.event
    let r := replay a x es
    History a x es y ∧ Prefix a x es y ∧ Lifetime a x es y ∧
    Isolated a y r.visible ∧
    (∀ s, Protects y s → Permissions a y s) ∧
    ∀ i z, Invoke a y i z →
      Response inc a y z i ∧ Checked inc a y z r i.event ∧
      Log.agrees a r i.event ∧ Reflects a z (Log.record a.table r i.event)

end MVCC.Isolation.Driver
