-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ShardDeviceClient

namespace MVCC.ShardDevice
open DeviceCall

theorem probe (r : Reply) (p) (fits : r.word < 256) : Passes (contains r p) 13 := by
  obtain ⟨w, k, n, b, m⟩ := r
  cases b <;> exact ⟨rfl, rfl, rfl, True.intro, fits⟩

theorem removed (r : Reply) (p) : Passes (forget r p) 7 :=
  ⟨rfl, rfl, rfl⟩

theorem inserted (r : Reply) (p) (fits : r.word < 256)
    (new : r.member = false) : Passes (record r p) 18 := by
  obtain ⟨w, k, n, b, m⟩ := r
  change m = false at new
  subst m
  cases b with
  | false => exact ⟨rfl, rfl, ⟨True.intro, fits⟩, fits⟩
  | true => exact ⟨rfl, rfl, True.intro, fits⟩

theorem law : Law := by
  intro x p r
  have links := Links.law.allOwnershipMir
  have fits : r.word < 256 := (Shards.bounds p).2
  exact ⟨DeviceCall.law _ _ _ links.link_contains _ (probe r p fits),
    DeviceCall.law _ _ _ links.link_forget _ (removed r p),
    fun miss => DeviceCall.law _ _ _ links.link_record _ (inserted r p fits miss)⟩

end MVCC.ShardDevice
