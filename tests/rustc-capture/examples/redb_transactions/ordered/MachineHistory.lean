-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReturningCall
import SaveOwner

namespace MVCC.MachineHistory
open Isolation PublicMap ReturningCall
open GuardOps (State)

structure Item where
  before : State
  source : ServiceOps.State
  call : Call
  after : State
  target : ServiceOps.State

def Item.op (v : Item) := input v.before v.call

-- A history consists of the returning invocations and ordinary
-- services. The range ledger follows the very same ordered calls.
inductive Run (f : File) (x : State) (s : ServiceOps.State) :
    List Item → State → ServiceOps.State → RangeLog.Ledger → RangeLog.Ledger → Prop where
  | nil {c} : Run f x s [] x s c c
  | snoc {xs y t op z u c d r} (past : Run f x s xs y t c d)
      (call : Admitted f y t z u op) (tick : RangeLog.Tick d (input y op).event r) :
    Run f x s (xs ++ [⟨y, t, op, z, u⟩]) z u c r

-- One output record per invocation in order, with exactly the
-- same initial and final logical and physical states at each step.
inductive Tracks (f : File) : List Item → List LiveDriver.Item → Prop where
  | nil : Tracks f [] []
  | snoc {xs ys x s op record y t} (past : Tracks f xs ys)
      (link : Linked f x s y t record op)
      (called : LiveDriver.Invoke f x s y t record)
      (checked : LiveDriver.Checked f ⟨x, s, record, y, t⟩)
      (counts : SaveOwner.At x) :
    Tracks f (xs ++ [⟨x, s, op, y, t⟩]) (ys ++ [⟨x, s, record, y, t⟩])

structure Replay (f : File) (x : State) (s : ServiceOps.State) (xs : List Item)
    (y : State) (t : ServiceOps.State) (c d : RangeLog.Ledger) : Prop where
  records : ∃ ys, Tracks f xs ys ∧ ys.map LiveDriver.Item.op = xs.map Item.op ∧
    LiveDriver.Run f x s ys y t c d ∧ LiveDriver.Replay f x s ys y t c d
  steps : PublicDriver.Run f x s (xs.map Item.op) y t c d
  history : PublicDriver.Replay f x s (xs.map Item.op) y t c d
  ready : LiveDriver.Ready f y t
  counts : SaveOwner.At y

def Law :=
  (∀ f x s xs y t c d, LiveDriver.Ready f x s →
    Run f x s xs y t c d → Replay f x s xs y t c d) ∧
  ∀ f pool bits xs y t d, Start f pool bits →
    Run f (World.empty [] pool) (PhysicalDriver.initial bits pool) xs y t RangeLog.blank d →
    Replay f (World.empty [] pool) (PhysicalDriver.initial bits pool) xs y t RangeLog.blank d

end MVCC.MachineHistory
