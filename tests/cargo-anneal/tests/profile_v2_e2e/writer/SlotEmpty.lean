-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SlotClient
import EmptyClient

namespace EmptyEdit
open Trusted.MirSemantics Trusted.Framework Update Update.Machine
open Spec Dispatch TreeFlow Public

noncomputable def probe (reader : StateTb → Option Out)
    (saved : CallerMemory → Nat := sliceTb.saved) :=
  Descent.Versioned.Slot.check (idle sliceTb Direct.Calls.deleteBytes)
    (Call.cut false sliceTb.c absent bytes)
    (Driver.initial sliceTb.c bytes true absent) reader saved

-- Evaluate the traversal with the actual Tree Borrows slot reader.
-- Supply neither a successful invocation nor a terminal step.
theorem slotCheck : probe (Caller.ReturnSlot.tagged sliceTb.e.program) = true := by
  redb_kernel_refl

example : ∃ out, Caller.ReturnSlot.CanRead 10 sliceTb.e
    (Caller.ReturnSlot.tagged sliceTb.e.program) sliceTb.f sliceTb.q out :=
  Descent.Versioned.Slot.readable (w := idle sliceTb Direct.Calls.deleteBytes)
    (m := Call.cut false sliceTb.c absent bytes)
    (init := Driver.initial sliceTb.c bytes true absent)
    (reader := Caller.ReturnSlot.tagged sliceTb.e.program) rfl .borrows slotCheck

-- Recompute this same traversal with the read missing, the result
-- replaced, or the header allocation lost on frame exit.
example : probe (fun _ => none) = false := by
  redb_kernel_refl

example : probe (fun z => (Caller.ReturnSlot.tagged sliceTb.e.program z).map
    fun out => { out with ret := .unit }) = false := by
  redb_kernel_refl

example : probe (fun z => (Caller.ReturnSlot.tagged sliceTb.e.program z).map
    fun out => { out with callerMem := ⟨[]⟩ }) = false := by
  redb_kernel_refl

-- Keep the slot, surviving memory and every earlier observation.
-- Only the saved publication count changes from zero to one.
example : probe (Caller.ReturnSlot.tagged sliceTb.e.program) (fun _ => 1) = false := by
  redb_kernel_refl

end EmptyEdit
