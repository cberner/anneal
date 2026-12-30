-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeviceImage
import LockRun

namespace MVCC.LockImage
open LockRun TypedCalls DeviceImage

-- Select the arithmetic check from the operation and the current
-- counts. Only an addition can encounter the upper bound. For a
-- release the existing reference must fit at entry.
def overflow (n k : Nat) : Job → Bool
  | .release => false
  | _ => full n k

structure Invocation (M : Type) where
  input : TypedPath.Input M
  view : View M State

abbrev Memory := ReplayDevice.Tracked State

variable {M : Type}

structure Started (i : Invocation M) (j : Job) (n k : Nat) : Prop where
  initial : j = .release → n + k < 18446744073709551615
  run : Starts j.body (device j (overflow n k j)) (begin j n k) i.input i.view

structure Bound (i : Invocation M) (j : Job) (n k : Nat) (t : Call) : Prop where
  room : n + k < 18446744073709551615
  checked : TypedPath.Checked j.body j.projection i.input t
  image : Image j.body (device j (full n k)) (begin j n k) i.input i.view
  returned : Returns j n k t
  result : report (i.view.read i.input.after) = expect n k j
  counted : ReaderFrames.Completed t ReaderCounts.changeCount
    (n + k + j.before) (n + k + j.after)

def Law :=
  ∀ j n k, Job.possible n j →
    ((∃ i : Invocation Memory, Started i j n k) ↔ n + k < 18446744073709551615) ∧
    ∀ M (i : Invocation M), Started i j n k →
      (∃ t, Bound i j n k t) ∧
        ∀ t, Uses j.body (j.path n) t → Bound i j n k t

end MVCC.LockImage
