-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SpanRunClient
import DeviceCallProof
import BuddyProof
import CallRecords

namespace MVCC.SpanRun
open Buddy DeviceCall Pages

theorem passesSize (size p : Nat) (shift : (page p).order ≤ 20)
    (fits : width size p < word) : Passes (sizeRequest size p) 4 :=
  ⟨rfl, rfl, rfl, ⟨True.intro, Nat.lt_of_le_of_lt shift (by decide)⟩, fits⟩

theorem passes (l : Layout) (p : Nat) (fits : stop l (page p) < word) :
    Passes (request l p) 16 := by
  have first : address l (page p) < word :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) fits
  have left : base l (page p).region < word :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) first
  have right : l.padding + (page p).index * width l.size p < word :=
    Nat.lt_of_le_of_lt (Nat.le_add_left _ _) first
  have offset := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) right
  have region := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) left
  exact ⟨rfl, rfl, rfl, ⟨⟨⟨⟨⟨⟨True.intro, offset⟩, right⟩,
    region⟩, left⟩, first⟩, fits⟩⟩

theorem law : Law := by
  intro l p shift fits
  have small : width l.size p < word := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) fits
  refine ⟨DeviceCall.law _ _ _ Links.law.allOwnershipMir.link_pageSize _
    (passesSize _ _ shift small),
    DeviceCall.law _ _ _ Links.law.allOwnershipMir.link_address _ (passes _ _ fits),
    ?_, ?_⟩
  · rw [stop, Nat.add_sub_cancel_left, capacity, Nat.mul_comm]
  · intro hp q hq sep
    exact Buddy.apart hp hq sep

end MVCC.SpanRun
