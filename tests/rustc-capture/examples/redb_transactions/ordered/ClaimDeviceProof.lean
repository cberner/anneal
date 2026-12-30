-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ClaimDeviceClient
import DeviceCallProof
import NativeWitness

namespace MVCC.ClaimDevice

theorem law : Law := by
  intro p hit id last
  have links := Links.law.allUnpersistedMir
  exact ⟨DeviceCall.law _ _ _ links.link_take _ (Client.claimed p hit id last),
    DeviceCall.law _ _ _ links.link_tryFree _ (Client.tried p hit),
    DeviceCall.law _ _ _ Links.law.allTableMir.link_volatileRelease _ (Client.called p hit),
    DeviceCall.law _ _ _ links.link_keep _ (Client.tested p hit)⟩

end MVCC.ClaimDevice
