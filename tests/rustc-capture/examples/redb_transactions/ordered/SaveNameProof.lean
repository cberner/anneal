-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SaveNameClient
import DeviceCallProof
import NativeWitness

namespace MVCC.SaveName
open DeviceCall

theorem entry (n tx) (room : n < 18446744073709551615) : Passes (outer n tx) 9 :=
  ⟨rfl, rfl, rfl, ⟨True.intro, room⟩, rfl⟩

theorem insert (n tx) (room : n < 18446744073709551615) : Passes (inner n tx false) 7 :=
  ⟨rfl, rfl, rfl, ⟨True.intro, room⟩, rfl⟩

theorem assigned (n tx) (room : n < 18446744073709551615) : Assigned n tx := by
  have links := Links.law.allSaveMir
  refine ⟨DeviceCall.law _ _ _ links.link_addEntry _ (entry n tx room),
    DeviceCall.law _ _ _ links.link_newEntry _ (insert n tx room), ?_⟩
  intro M i start
  have bad := (DeviceImage.image start).replay _ (Nat.le_add_right i.input.blocks.length 7)
  rw [Client.duplicate] at bad
  cases bad

theorem law : Law := by
  intro M s tx ordered room
  exact ⟨assigned _ tx room, fun p mem eq =>
    Nat.ne_of_lt (ordered.1 p mem) (Nat.succ.inj eq)⟩

end MVCC.SaveName
