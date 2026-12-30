-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReplayDevice

namespace MVCC.DeviceImage
open MirView ControllerPath MirEval

-- The service decodes memory, including its local invariant for
-- interpreting the primitive ABI. There is no list of decisions,
-- list of events, final value or running time in the contract.
structure View (M D : Type) where
  read : M → D
  valid : M → Prop

def instruction (code : Block) : Instruction → Prop
  | .statement s => s ∈ code.statements
  | .edge t => t = code.edge

def test : Edge → MirView.Input → Prop
  | .switch a _ _, i | .check a _ _ _ _, i => i = a
  | _, _ => False

variable {M D : Type}

-- A successful primitive has the corresponding effect on the device.
-- Only switch and assertion operands require numeric observations,
-- in the state at the edge, before performing the transfer.
structure Local (b : Body) (m : Machine M) (d : Device D) (v : View M D) : Prop where
  effect : ∀ pc code op x y, fetch b pc = some code → instruction code op →
    v.valid x → m.perform pc op x y →
    d.execute pc op (v.read x) = some (v.read y) ∧ v.valid y
  scalar : ∀ pc code i x y n, fetch b pc = some code → test code.edge i →
    v.valid x → m.perform pc (.edge code.edge) x y → m.scalar x i = some n →
    d.scalar (v.read x) i = some n

structure Starts (b : Body) (d : Device D) (u : D) (x : TypedPath.Input M)
    (v : View M D) : Prop where
  admitted : TypedPath.Admitted b x
  steps : Local b x.machine d v
  valid : v.valid x.before
  initial : v.read x.before = u

structure Image (b : Body) (d : Device D) (u : D) (x : TypedPath.Input M)
    (v : View M D) : Prop where
  valid : v.valid x.after
  projected : Run b d.machine (some 0) u x.blocks (v.read x.after)
  -- Two returns of the original machine can still differ on memory
  -- outside the projection. They agree on branches and observed state.
  fixed : ∀ ws z, Run b x.machine (some 0) x.before ws z →
    ws = x.blocks ∧ v.read z = v.read x.after
  replay : ∀ n, x.blocks.length ≤ n →
    run d b n (some 0) u = some (x.blocks, v.read x.after)

def tracked (D : Type) : View (ReplayDevice.Tracked D) D :=
  ⟨ReplayDevice.Tracked.data, fun _ => True⟩

def Law :=
  (∀ (M D : Type) b (d : Device D) u (x : TypedPath.Input M) v,
    Starts b d u x v → Image b d u x v) ∧
  ∀ (D S : Type) [DecidableEq S] (d : Device D) (read : D → S) (act : Service S)
    b n u vs y,
    run (ReplayDevice.lift d read act) b n (some 0) (ReplayDevice.start u) = some (vs, y) →
    Starts b d u (ReplayDevice.actual d read act u vs y) (tracked D)

end MVCC.DeviceImage
