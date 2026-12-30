-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import QueueDevice
import ProcessDevice
import ClaimImage

namespace MVCC.ProcessImage
open ProcessLines QueueDevice

abbrev Operation (M : Type) := DeviceCall.Invocation M (Machine Log)

structure Row (M C : Type) where
  copy : Operation M
  tests : List (ClaimImage.Calls C)
  replace : Operation M

structure Calls (M C W : Type) where
  range : Operation M
  rows : List (Row M C)
  process : DeviceCall.Invocation W (Machine ProcessDevice.State)

abbrev Sample := Calls (ReplayDevice.Tracked (Machine Log))
  (ReplayDevice.Tracked ClaimDevice.State) (ReplayDevice.Tracked (Machine ProcessDevice.State))

variable {M C W : Type}

-- The nested filter runs left to right. The allocation index for
-- each page is the one left by the preceding predicate, including
-- across rows. The vector handed to replace is the filter output.
def Testing (s : Unpersisted.State) : List Nat → List (ClaimImage.Calls C) → Prop
  | [], [] => True
  | p :: ps, i :: rest =>
    ClaimImage.Started s p i ∧ Testing (ClaimFrames.after s p) ps rest
  | _, _ => False

def Copying (s : Unpersisted.State) : Rows → List (Row M C) → Prop
  | [], [] => True
  | (k, ps) :: rows, a :: rest =>
    let out := collect s ps
    DeviceCall.Started (copy k ps) a.copy ∧ Testing s ps a.tests ∧
      DeviceCall.Started (replace k out.kept) a.replace ∧ Copying out.state rows rest
  | _, _ => False

def Tested (s : Unpersisted.State) :
    List Nat → List (ClaimImage.Calls C) → List ClaimFrames.Visit → Prop
  | [], [], [] => True
  | p :: ps, i :: rest, t :: visits =>
    ClaimImage.Applied s p i t ∧ Tested (ClaimFrames.after s p) ps rest visits
  | _, _, _ => False

def Copied (s : Unpersisted.State) : Rows → List (Row M C) → List Line → Prop
  | [], [], [] => True
  | (k, ps) :: rows, a :: rest, t :: ts =>
    let out := collect s ps
    DeviceCall.Bound (copy k ps) a.copy t.copy ∧ Tested s ps a.tests t.visits ∧
      DeviceCall.Bound (replace k out.kept) a.replace t.replace ∧ Copied out.state rows rest ts
  | _, _, _ => False

structure Started (s : Unpersisted.State) (lo hi : Nat) (data : Data)
    (i : Calls M C W) : Prop where
  range : DeviceCall.Started (QueueDevice.range data lo hi) i.range
  copied : Copying s (selected lo hi data) i.rows
  worker : DeviceCall.Started (ProcessDevice.request s lo hi data) i.process

structure Applied (s : Unpersisted.State) (lo hi : Nat) (data : Data)
    (i : Calls M C W) (t : ProcessFrames.Stack) : Prop where
  range : DeviceCall.Bound (QueueDevice.range data lo hi) i.range t.range
  copied : Copied s (selected lo hi data) i.rows t.lines
  worker : DeviceCall.Bound (ProcessDevice.request s lo hi data) i.process t.process
  bound : ProcessFrames.Bound s lo hi (selected lo hi data) t
  seen : ProcessFrames.Seen s lo hi (selected lo hi data) t
  -- The original machine has this same return effect whenever
  -- its primitive operations implement the cursor frame.
  summary : ∀ read : W → ProcessFrames.Cursor,
    MirView.Frame i.process.input.op read
        (TypedCalls.listen ProcessFrames.relevant ProcessFrames.step) →
    read i.process.input.before = ProcessFrames.start s (selected lo hi data) →
    read i.process.input.after = ProcessFrames.finish s (selected lo hi data)

def Law :=
  (∀ s lo hi data, ∃ i : Sample, Started s lo hi data i) ∧
  ∀ s lo hi data M C W (i : Calls M C W), Started s lo hi data i →
    (∃ t, Applied s lo hi data i t) ∧
      ∀ other a b src, Started other a b src i →
        a = lo ∧ b = hi ∧ selected a b src = selected lo hi data

end MVCC.ProcessImage
