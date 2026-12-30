-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SaveGuardClient
import DeviceCallProof
import NativeWitness

namespace MVCC.SaveGuard
open DeviceCall

theorem give : Passes transfer 6 := ⟨rfl, rfl, rfl⟩

theorem set (name) : Passes (persist name) 2 := ⟨rfl, rfl, rfl⟩

theorem answer (b) : Passes (owns b) 7 := by
  cases b <;> exact ⟨rfl, rfl⟩

theorem forgotten (name b) : Passes (handle name b) 8 := by
  cases b <;> exact ⟨rfl, rfl, rfl⟩

theorem dropped (b) : Passes (guard b) 14 := by
  cases b <;> exact ⟨rfl, rfl⟩

theorem law : Law := by
  have links := Links.law.allSaveMir
  refine ⟨DeviceCall.law _ _ _ links.link_transfer _ give, ?_⟩
  intro name
  refine ⟨DeviceCall.law _ _ _ links.link_setPersistent _ (set name), ?_⟩
  intro b
  exact ⟨DeviceCall.law _ _ _ links.link_ownsPin _ (answer b),
    DeviceCall.law _ _ _ links.link_saveDrop _ (forgotten name b),
    DeviceCall.law _ _ _ Links.law.allTxReadMir.link_guardDrop _ (dropped b)⟩

end MVCC.SaveGuard
