-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import AllocEntryClient
import AllocRunProof

namespace MVCC.AllocEntry
open AllocCells DeviceCall PoolFrames

private theorem workers (g : Geometry) (n p : Nat) (m : Method) :
    Valid (worker g n p m (.ok (value g p))) := by
  have run : Passes (worker g n p m (.ok (value g p))) 8 := by
    cases m with
    | lowest => exact ⟨rfl, rfl, rfl, rfl, True.intro⟩
    | policy b => cases b <;> exact ⟨rfl, rfl, rfl, rfl, True.intro⟩
  cases m with
  | lowest => exact DeviceCall.law _ _ _ Links.law.allBuddyMir.link_lowest _ run
  | policy b =>
    cases b with
    | false => exact DeviceCall.law _ _ _ Links.law.allBuddyMir.link_allocate _ run
    | true => exact DeviceCall.law _ _ _ Links.law.allBuddyMir.link_lowest _ run

private theorem entries (g : Geometry) (n p : Nat) (m : Method) :
    Valid (entry g n p m (.ok (value g p))) := by
  have run : Passes (entry g n p m (.ok (value g p))) 18 := by
    cases m with
    | lowest => exact ⟨rfl, rfl, rfl, rfl, True.intro⟩
    | policy b => cases b <;> exact ⟨rfl, rfl, rfl, rfl, True.intro⟩
  cases m with
  | lowest => exact DeviceCall.law _ _ _ Links.law.allAllocationMir.link_lowest _ run
  | policy b => exact DeviceCall.law _ _ _ Links.law.allAllocationMir.link_allocate _ run

theorem law : Law := by
  intro g n p sized
  constructor
  · intro m grow
    have inner := (AllocRun.law _ _ _ sized (GrantFrames.low m) grow).helper
    obtain ⟨u, h⟩ := inner.available
    have returned : result u = .ok (value g p) :=
      (DeviceCall.Client.outcome inner h).1
    have valid := workers g n p m
    rw [← returned] at valid
    obtain ⟨w, a⟩ := valid.available
    have outer : result w = .ok (value g p) :=
      (DeviceCall.Client.outcome valid a).1
    have entryOk := entries g n p m
    rw [← outer] at entryOk
    obtain ⟨e, b⟩ := entryOk.available
    exact ⟨⟨u, w, e⟩, h, a, b⟩
  · intro M t x a used start
    have inner := (AllocRun.law _ _ _ sized (GrantFrames.low a.method) a.grow).helper
    have h := inner.bound _ t.helper start.helper _ used.helper
    have returned : result t.helper = .ok (value g p) := h.result.1
    have valid := workers g n p a.method
    rw [← returned] at valid
    have w := valid.bound _ t.worker start.worker _ used.worker
    have outer : result t.worker = .ok (value g p) := w.result.1
    have entryOk := entries g n p a.method
    rw [← outer] at entryOk
    have e := entryOk.bound _ t.entry start.entry _ used.entry
    exact ⟨h, w, e, e.result.1⟩

end MVCC.AllocEntry
