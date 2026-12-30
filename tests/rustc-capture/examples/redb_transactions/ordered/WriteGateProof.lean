-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriteGateClient

namespace MVCC.WriteGate
open DeviceCall AllocCells

theorem valid (g p r) (fits : Fits g p r) : Valid (request g p r) := by
  apply DeviceCall.law _ _ _ Links.law.allAllocationMir.link_writeAccess 24
  cases r with
  | order => exact Client.order _ _ _
  | writable => exact (Client.invoked _ _ (SpanRun.law g.layout p fits.1 fits.2)).1
  | storage => exact (Client.invoked _ _ (SpanRun.law g.layout p fits.1 fits.2)).2 _

theorem unique (g p r alt)
    (pathEq : path alt = path r) (answer : result g p alt = result g p r) : alt = r := by
  cases alt <;> cases r <;> cases pathEq <;> cases answer <;> rfl

theorem law : Law := by
  intro g low p r fits
  have memory := valid g p r fits
  have wrapper := (PageDevice.law g low p).2.1
  refine ⟨memory, ?_, ?_⟩
  · obtain ⟨i, first⟩ := memory.available
    obtain ⟨j, second⟩ := (wrapper (AllocEntry.result i)).available
    exact ⟨⟨i, j⟩, first, second⟩
  intro M i start
  have outer := wrapper (AllocEntry.result i.inner)
  obtain ⟨t, a⟩ := memory.records
  obtain ⟨u, b⟩ := outer.records
  have checked := memory.bound M _ start.1 _ a
  have access := outer.bound M _ start.2 _ b
  have forwarded : AllocEntry.result i.outer = AllocEntry.result i.inner := access.result.1
  have actual : AllocEntry.result i.inner = result g p r := checked.result.1.1
  refine ⟨⟨t, checked⟩, ⟨u, access⟩, checked.result.1.2, forwarded, forwarded.trans actual, ?_⟩
  intro alt ok other
  have same := valid g p alt ok
  exact unique _ _ _ _
    ((DeviceCall.Client.path same other.1).symm.trans (DeviceCall.Client.path memory start.1))
    ((DeviceCall.Client.outcome same other.1).1.1.symm.trans actual)

end MVCC.WriteGate
