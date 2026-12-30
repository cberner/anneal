-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PostImageClient
import BarrierImageProof
import DeferredImageProof
import PostDeviceProof
import AfterReleaseProof

namespace MVCC.PostImage
open Outcome PostCalls

variable {M W C B : Type} {i : Calls M W C B} {ps : List Nat} {b : Bool}
  {a : PostDevice.Action}

theorem available (ps b a) (extra) : ∃ i : Sample, Runs ps b a i ∧ i.extra = extra := by
  obtain ⟨callbacks, order⟩ := AfterRelease.law.2.1 ps
  obtain ⟨worker, run⟩ := PostDevice.law.1 b a
  exact ⟨⟨worker, callbacks, extra⟩, ⟨order, run⟩, rfl⟩

theorem barrier (job : Job) : ∃ i : Option (Extra TagImage.Memory
    (ReplayDevice.Tracked BarrierRun.State)), Saving job i := by
  cases job with
  | save system io more pin =>
    obtain ⟨memory, ran⟩ := BarrierImage.law.1 io
    obtain ⟨tracker, checked⟩ := DeferredImage.available more (registration io pin)
    exact ⟨some ⟨memory, tracker⟩, ran, checked⟩
  | _ => exact ⟨none, trivial⟩

theorem start {sweep} (eq : pages ps sweep = ps) : ∃ i : Option Sample, Started ps sweep i := by
  cases sweep with
  | off => exact ⟨none, eq.symm⟩
  | extract b =>
    obtain ⟨i, h⟩ := available ps b (.extract (!ps.isEmpty)) none
    exact ⟨some i, h⟩
  | empty b =>
    obtain ⟨i, h⟩ := available ps b .empty none
    exact ⟨some i, eq.symm, h⟩
  | freed b p rest job =>
    obtain ⟨extra, saved⟩ := barrier job
    obtain ⟨i, h, rfl⟩ := available ps b (.attempt (afterJob job)) extra
    exact ⟨some i, eq.symm, h, saved⟩

theorem registrationAt {r more} {inv : Option (TagImage.Invocation M)} {t}
    (h : DeferredImage.Adding more r inv) (ok : DeferredCalls.PinCall more r t) :
    DeferredImage.Added more r inv t := by
  cases r with
  | register pin =>
    cases inv with
    | none => cases h
    | some i =>
      cases t with
      | none => cases ok
      | some t =>
        have valid := PinRun.law.1 more pin
        exact (TagImage.law.2 _ _ Links.law.allPublishMir.link_register
          valid _ i h).2.1 t ((valid.2.1 t).mp ok)
  | _ =>
    cases inv <;> cases t <;> first | trivial | cases h | cases ok

theorem finish {job} {extra : Option (Extra M B)} {t}
    (h : Saving job extra) (ok : Save job t) : Finished job extra t := by
  cases job with
  | save system io more pin =>
    cases extra with
    | none => cases h
    | some i =>
      cases t with
      | none => cases ok
      | some t =>
        exact ⟨(BarrierImage.law.2 _ _ _ h.1).2.1 _ ok.1, registrationAt h.2 ok.2⟩
  | _ =>
    cases extra <;> cases t <;> first | trivial | cases h | cases ok

def returned (i : Option (Calls M W C B)) :=
  i.map fun z => (z.worker.view.read z.worker.after).locals 0

def input (i : Option (Calls M W C B)) := (i.map Calls.callbacks).getD []

theorem reads (h : Runs ps b a i) :
    AfterRelease.Batch i.callbacks ps ∧
      (i.worker.view.read i.worker.after).locals 0 = .result (PostDevice.summary a).failed :=
  ⟨h.1, congrArg PostDevice.Result.result (PostDevice.law.2 _ _ _ _ h.2).result⟩

theorem result {sweep} {calls : Option (Calls M W C B)} (h : Started ps sweep calls) :
    pages ps sweep = ps ∧ AfterRelease.Batch (input calls) ps ∧
      returned calls = (response sweep).map TagRun.Cell.result := by
  cases sweep with
  | off =>
    cases calls with
    | some => cases h
    | none => exact ⟨h.symm, h.symm ▸ AfterRelease.Batch.nil, rfl⟩
  | extract b =>
    cases calls with
    | none => cases h
    | some i => exact ⟨rfl, h.1.1, congrArg some (reads h.1).2⟩
  | empty b =>
    cases calls with
    | none => cases h
    | some i => exact ⟨h.1.symm, h.2.1.1, congrArg some (reads h.2.1).2⟩
  | freed b p rest job =>
    cases calls with
    | none => cases h
    | some i => exact ⟨h.1.symm, h.2.1.1, congrArg some (reads h.2.1).2⟩

end MVCC.PostImage
