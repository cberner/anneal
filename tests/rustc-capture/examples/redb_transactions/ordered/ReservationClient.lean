-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Reservation
import MemoryOpsProof

namespace MVCC.Reservation.Client
open BitmapOps Pages
open BitmapPool.Client (full)

def empty : Store := fun _ => none
def grew := BitmapOps.put full (page 0) false
def allocated := BitmapOps.put grew (page 0) true

theorem extension : Grow empty full true grew := by
  have fresh : BitmapPool.Extends empty full [] (page 0) := by
    refine ⟨0, Nat.zero_le _, ?_, ?_⟩
    · rintro _ ⟨_, h⟩
      cases h
    · rintro _ (h | h) <;> cases h
  exact .more .same fresh .clear

theorem issued (low : Bool) : Issue empty full true low 0 allocated [] := by
  have all : BitmapPool.Lists full [] :=
    fun _ => ⟨fun h => (by cases h), fun h => by cases h⟩
  have take : Take grew (page 0) allocated := .hit (hints := []) rfl
  refine ⟨grew, extension, ?_, MemoryOps.Client.mark (all.clear _), .nil⟩
  cases low with
  | false => exact .normal take
  | true => exact .lowest (.initial take) .done

-- Even a new log with all other inputs unchanged cannot use the
-- extension on the first attempt. No unset bit existed before it.
theorem withoutGrowth (law : Law) (low : Bool) :
    ¬Issue empty full false low 0 allocated [] := by
  intro call
  obtain ⟨q, free⟩ := law.2 _ _ _ _ _ _ call
  cases free

end MVCC.Reservation.Client
