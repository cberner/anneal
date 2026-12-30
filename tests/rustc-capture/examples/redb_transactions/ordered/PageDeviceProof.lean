-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageDeviceClient
import DeviceCallProof
import NativeWitness

namespace MVCC.PageDevice
open DeviceCall

theorem law : Law := by
  intro g low p
  have links := Links.law.allAllocationMir
  refine ⟨DeviceCall.law _ _ _ Links.law.allTxEditMir.link_defer 3 ?_, ?_, ?_⟩
  · exact ⟨rfl, rfl, rfl⟩
  · intro answer
    exact DeviceCall.law _ _ _ links.link_mutable 3 ⟨rfl, rfl, rfl⟩
  intro b
  refine ⟨DeviceCall.law _ _ _ links.link_uncommitted 3 ⟨rfl, rfl, rfl⟩,
    DeviceCall.law _ _ _ links.link_freeOwned 8 ?_,
    DeviceCall.law _ _ _ links.link_conditional 6 ?_⟩
  · cases b <;> exact ⟨rfl, rfl, rfl⟩
  · cases b <;> exact ⟨rfl, rfl, rfl⟩

end MVCC.PageDevice
