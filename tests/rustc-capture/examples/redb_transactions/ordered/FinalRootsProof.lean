-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FinalRootsClient
import ChecksumWritesProof

namespace MVCC.FinalRoots
open PublicMap TreeStorage TableBytes

theorem law : Law := by
  intro f s r n v held sum
  have shape : Holds f.format s (finish r sum) n v := by
    cases r with
    | none => exact held
    | some b =>
      cases v with
      | none => cases held.1
      | some view => exact ⟨⟨held.1.1, sum.isLt, held.1.2.2⟩, held.2⟩
  refine ⟨?_, shape, ?_, ?_⟩
  · cases r <;> rfl
  · cases r with
    | none =>
      change read (encode (decode TableBytes.empty)) = some none
      rw [bytes]
      rfl
    | some b =>
      cases v with
      | none => cases held.1
      | some view =>
        have ok := (rootFacts held.2.1).1
        have h : b.count < 2 ^ 64 := held.1.2.2.symm ▸ held.2.2
        change read (encode (decode (live b.count (atPage b.page) sum.toNat b.count))) =
          some (some ⟨b.page, sum.toNat, b.count⟩)
        rw [bytes, held.1.1, address ok, recordLive _ _ _ _ ok sum.isLt h]
        rfl
  · exact ((DirectoryMap.law f.format f.extra f.name s _).1 _ _ shape).2.trans
      ((DirectoryMap.law f.format f.extra f.name s r).1 _ _ held).2.symm

end MVCC.FinalRoots
