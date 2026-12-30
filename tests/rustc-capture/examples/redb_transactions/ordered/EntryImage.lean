-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeviceImage
import DecrementRun

namespace MVCC.EntryImage
open DecrementRun DeviceImage TypedCalls MirEvidenceTxReadMir

structure Invocation (M : Type) where
  input : TypedPath.Input M
  view : View M State

abbrev Memory := ReplayDevice.Tracked State

variable {M : Type}

def Started (i : Invocation M) (entry : Option Nat) :=
  Starts body_decrement device (start entry) i.input i.view

structure Bound (i : Invocation M) (n : Nat) (t : Call) : Prop where
  checked : TypedPath.Checked body_decrement TxReadMir.decrement i.input t
  seen : Seen n t
  image : Image body_decrement device (initialState n) i.input i.view
  saved : (i.view.read i.input.after).saved = some n
  entry : (i.view.read i.input.after).entry = ReaderCounts.present n
  removed : (i.view.read i.input.after).removed = (n == 0)

-- Infer the predecessor from a return. In particular the device
-- cannot simulate a normal return with a zero or missing count.
def Law :=
  (∀ n, ∃ i : Invocation Memory, Started i (some (n + 1))) ∧
  ∀ M (i : Invocation M) x, Started i x →
    ∃ n, x = some (n + 1) ∧ (∃ t, Bound i n t) ∧
      ∀ t, Uses body_decrement (ReaderFrames.releasePath n) t → Bound i n t

end MVCC.EntryImage
