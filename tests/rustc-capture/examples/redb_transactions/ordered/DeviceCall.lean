-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeviceImage

namespace MVCC.DeviceCall
open MirView ControllerPath DeviceImage TypedCalls

-- The finite calculation produces one witness on a deterministic
-- service. It bounds neither the input machine nor the driver.
structure Request (D : Type) where
  body : Body
  projection : Flow.Body
  device : MirEval.Device D
  initial : D
  path : List Nat
  post : D → Prop

structure Invocation (M D : Type) where
  input : TypedPath.Input M
  view : View M D

variable {M D : Type}

abbrev Sample (D : Type) := Invocation (ReplayDevice.Tracked D) D

def Started (q : Request D) (i : Invocation M D) :=
  Starts q.body q.device q.initial i.input i.view

def ignoreState (_ : D) := ()
def ignoreEvent : Service Unit := fun _ _ => some ()

def execute (q : Request D) (fuel : Nat) :=
  MirEval.run (ReplayDevice.lift q.device ignoreState ignoreEvent)
    q.body fuel (some 0) (ReplayDevice.start q.initial)

def Passes (q : Request D) (fuel : Nat) :=
  match execute q fuel with
  | none => False
  | some (vs, y) => decisions vs = q.path ∧ q.post y.data

structure Bound (q : Request D) (i : Invocation M D) (t : Call) : Prop where
  used : Uses q.body q.path t
  checked : TypedPath.Checked q.body q.projection i.input t
  image : Image q.body q.device q.initial i.input i.view
  result : q.post (i.view.read i.input.after)

structure Valid (q : Request D) : Prop where
  available : ∃ i : Sample D, Started q i
  records : ∃ t, Uses q.body q.path t
  bound : ∀ M (i : Invocation M D), Started q i → ∀ t, Uses q.body q.path t → Bound q i t

def Law :=
  ∀ D (q : Request D) name, Matches q.body name q.projection →
    ∀ fuel, Passes q fuel → Valid q

end MVCC.DeviceCall
