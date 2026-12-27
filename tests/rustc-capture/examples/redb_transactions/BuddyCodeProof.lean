-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BuddyCode
import OwnershipProof

namespace MVCC.BuddyCode

theorem tracking : Tracking :=
  ⟨rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
theorem addresses : Addresses := ⟨OwnershipCode.address, rfl⟩
theorem release : Release := ⟨rfl, rfl, rfl⟩
theorem allocate : Allocate := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem search : Search := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem merge : Merge := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem split : Split := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem lowest : Lowest :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem law : Law :=
  ⟨tracking, addresses, release, allocate, search, merge, split, lowest⟩

end MVCC.BuddyCode
