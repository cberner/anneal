-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import AllocFailureClient
import AllocEntryProof

namespace MVCC.AllocFailure
open AllocCells DeviceCall PoolFrames Pages
open Buddy (address stop)

private theorem span (g : Geometry) (p : Nat) (tail : List Effect)
    (bytes : stop g.layout (page p) - address g.layout (page p) = capacity g.size p) :
    let a := address g.layout (page p)
    let len := stop g.layout (page p) - a
    [Effect.unlock, .write a len 1] ++ tail =
      .unlock :: .write a (capacity g.size p) 1 :: tail := by
  dsimp
  rw [bytes]

private theorem failedWrite (g : Geometry) (n p : Nat) (m : Method) (grew : Bool) (e : Nat)
    (bounds : SpanRun.Checked g.layout p) :
    Passes (helper g n m (.write p grew) e) 48 := by
  have test : address g.layout (page p) ≤ stop g.layout (page p) :=
    Nat.le_add_right _ _
  cases grew
  · have out := span g p (List.drop 2 (AllocRun.effects g n p (GrantFrames.low m) false))
      bounds.bytes
    exact ⟨rfl, rfl, out, rfl, True.intro, test⟩
  · have out := span g p (List.drop 2 (AllocRun.effects g n p (GrantFrames.low m) true))
      bounds.bytes
    exact ⟨rfl, rfl, out, rfl, True.intro, test⟩

private theorem inner {g : Geometry} {n : Nat} {point} (ok : Legal g n point)
    (m : Method) (e : Nat) :
    Valid (CeilRun.request (GrantSize.units g.size n)) ∧ Valid (helper g n m point e) := by
  have source := Links.law.allBuddyMir.link_allocateHelper
  cases point with
  | grow =>
    have path : Passes (helper g n m .grow e) 36 :=
      ⟨rfl, rfl, rfl, rfl, True.intro⟩
    exact ⟨(CeilRun.law _ ok.2.2).1, DeviceCall.law _ _ _ source _ path⟩
  | write p grew =>
    have bounds := AllocRun.law _ _ _ ok (GrantFrames.low m) grew
    exact ⟨bounds.rounding, DeviceCall.law _ _ _ source _
      (failedWrite g n p m grew e bounds.width)⟩

private theorem workers (g : Geometry) (n : Nat) (m : Method) (e : Nat) :
    Valid (worker g n m (.failed e) e) := by
  have run : Passes (worker g n m (.failed e) e) 8 := by
    cases m with
    | lowest => exact ⟨rfl, rfl, rfl, rfl, True.intro⟩
    | policy b => cases b <;> exact ⟨rfl, rfl, rfl, rfl, True.intro⟩
  cases m with
  | lowest => exact DeviceCall.law _ _ _ Links.law.allBuddyMir.link_lowest _ run
  | policy b =>
    cases b with
    | false => exact DeviceCall.law _ _ _ Links.law.allBuddyMir.link_allocate _ run
    | true => exact DeviceCall.law _ _ _ Links.law.allBuddyMir.link_lowest _ run

private theorem entries (g : Geometry) (n : Nat) (m : Method) (e : Nat) :
    Valid (entry g n m (.failed e) e) := by
  have run : Passes (entry g n m (.failed e) e) 18 := by
    cases m with
    | lowest => exact ⟨rfl, rfl, rfl, rfl, True.intro⟩
    | policy b => cases b <;> exact ⟨rfl, rfl, rfl, rfl, True.intro⟩
  cases m with
  | lowest => exact DeviceCall.law _ _ _ Links.law.allAllocationMir.link_lowest _ run
  | policy b => exact DeviceCall.law _ _ _ Links.law.allAllocationMir.link_allocate _ run

theorem law : Law := by
  intro g n point legal m e
  obtain ⟨order, valid⟩ := inner legal m e
  have work := workers g n m e
  have outer := entries g n m e
  refine ⟨order, valid, work, outer, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := valid.available
    have reply : AllocEntry.result i = .failed e :=
      (DeviceCall.Client.outcome valid hi).1
    obtain ⟨j, hj⟩ := work.available
    have returned : AllocEntry.result j = .failed e :=
      (DeviceCall.Client.outcome work hj).1
    obtain ⟨k, hk⟩ := outer.available
    refine ⟨⟨i, j, k⟩, hi, ?_, ?_⟩
    · rw [← reply] at hj
      exact hj
    · rw [← returned] at hk
      exact hk
  · intro M t began
    have h := DeviceCall.Client.outcome valid began.helper
    have fromHelper : AllocEntry.result t.helper = .failed e := h.1
    rw [← fromHelper] at work
    have w := DeviceCall.Client.outcome work began.worker
    have fromWorker : AllocEntry.result t.worker = .failed e := w.1
    rw [← fromWorker] at outer
    have done := DeviceCall.Client.outcome outer began.entry
    have workerLog : log t.worker = [.helper g n (Slots.bit (GrantFrames.low m))] := w.2.1
    have entryLog : log t.entry = [.allocate g n (GrantFrames.low m)] := done.2.1
    refine ⟨h.2.1, workerLog, entryLog, ⟨h.1, w.1, done.1⟩, ?_⟩
    intro p
    rw [workerLog, entryLog]
    constructor <;> intro mem <;> cases List.mem_singleton.mp mem

end MVCC.AllocFailure
