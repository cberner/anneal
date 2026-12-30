-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeviceCall
import BarrierRun

namespace MVCC.BarrierImage
open MirEvidencePublishMir BarrierRun TypedCalls DeviceCall

abbrev Sample := DeviceCall.Sample State
abbrev CallOf (M : Type) := Invocation M State

variable {M : Type}

def Started (i : CallOf M) (io : Bool) :=
  DeviceImage.Starts body_barrier (device io) begin i.input i.view

def output (i : CallOf M) := i.view.read i.input.after

def Released {V : Type} (x : TypedPath.Input M) (h : Header V) (v : Version V)
    (result : WriterMemory.Result V) :=
  ∀ read : M → WriterMemory.State V,
    MirView.Frame x.op read (listen WriterMemory.relevant (WriterMemory.step v)) →
    read x.before = WriterMemory.initialState h →
    (read x.after).guard = .idle ∧ (read x.after).exposed = result.header ∧
      (read x.after).releases = result.releases

-- Interpret the guard phase of this very return on the caller's
-- slots. A barrier failure leaves both the pending set and the
-- secondary slot alone. The successful path orders the writes and
-- exposes the new header only on the state guard's release.
structure Applied (i : CallOf M) (io : Bool) (t : Call) : Prop where
  used : Uses body_barrier [Slots.bit io] t
  checked : TypedPath.Checked body_barrier PublishMir.barrier i.input t
  reply : (output i).reply = some io ∧ Flow.reply t.events = (output i).reply
  pages : (output i).extended = !io ∧ (output i).ordered = !io
  frames : ∀ (V : Type) (h : Header V) (v : Version V),
    Released i.input h v (HeaderFrames.deferred h v io)
  visible : ∀ (V : Type) (h : Header V) (v : Version V),
    let y := memory h v (output i).phase
    HeaderFrames.ResultOf h v t (HeaderFrames.deferred h v io) ∧
    y.exposed = (HeaderFrames.deferred h v io).header ∧
    y.releases = (HeaderFrames.deferred h v io).releases

def Law :=
  (∀ io, ∃ i : Sample, Started i io) ∧
  ∀ M (i : CallOf M) io, Started i io →
    (∃ t, Applied i io t) ∧
    (∀ t, Uses body_barrier [Slots.bit io] t → Applied i io t) ∧
    ∀ other, Started i other → other = io

end MVCC.BarrierImage
