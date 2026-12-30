-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ClaimImageClient
import ClaimDeviceProof
import RecycleRunProof
import MarkFramesProof
import ClaimFramesProof
import UnpersistedProof

namespace MVCC.ClaimImage
open Unpersisted DeviceCall

variable {s : State} {p : Nat} {t : ClaimFrames.Visit}

theorem recycled (input : ClaimFrames.Filter s p t) (hit : s.pages p = true) :
    Recycled p t := by
  intro x a bound
  have h := input.nested.helper
  rw [hit] at h
  refine ⟨?_, (MarkFrames.law.2 x false p).1 a bound, ?_⟩
  · cases e : t.nested.release with
    | none => rw [e] at h; cases h
    | some z =>
      rw [e] at h
      exact congrArg some (((TypedSteps.law _).2 []).2 z _ h bound.worker.helper)
  · intro _ q _ g fits
    have checked := RecycleRun.law g p fits q.order
    exact ⟨checked, fun W i start => checked.helper.bound W i start _ bound.worker.helper⟩

theorem journal {M} {i : Calls M} (seen : ClaimFrames.Applied s p t)
    (answer : value i.claim = ClaimDevice.bit (s.pages p)) :
    ∀ base d, Matches base d s →
      (value i.claim = .scalar 1 ↔ ∃ a, d.journal p = some a ∧ base < a.born) ∧
      (value i.claim = .scalar 1 →
        Matches base (Reclaim.release d p) (ClaimFrames.after s p)) := by
  intro base d agree
  obtain ⟨live, _, removed, _⟩ := Unpersisted.law.1 base d s agree p
  rw [answer, ← live, seen.nested.outcome, ClaimFrames.after]
  cases s.pages p with
  | true => exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun _ => removed⟩
  | false =>
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intro h <;> cases h

theorem law : Law := by
  constructor
  · intro s p
    obtain ⟨take, free, call, test⟩ :=
      ClaimDevice.law p (s.pages p) (s.allocation p) (tracking s p).2
    obtain ⟨a, ha⟩ := take.available
    obtain ⟨b, hb⟩ := free.available
    obtain ⟨c, hc⟩ := call.available
    obtain ⟨d, hd⟩ := test.available
    exact ⟨⟨a, b, c, d⟩, ha, hb, hc, hd⟩
  intro s p M i start
  obtain ⟨takeOk, free, call, test⟩ :=
    ClaimDevice.law p (s.pages p) (s.allocation p) (tracking s p).2
  obtain ⟨t, input⟩ := ClaimFrames.visits s p
  have same : (s.allocation p).isSome = (tracking s p).1 := by
    unfold tracking
    cases s.allocation p <;> rfl
  have owned := input.nested.owned
  rw [← same] at owned
  have a := takeOk.bound _ _ start.claim _ owned
  have b := free.bound _ _ start.attempt _ input.nested.free
  have c := call.bound _ _ start.callback _ input.callback
  have d := test.bound _ _ start.keep _ input.test
  have seen := ClaimFrames.applied input
  refine ⟨⟨t, a, b, c, d, ?_, input, seen, ?_, recycled input,
    journal (i := i) seen a.result.1⟩, ?_⟩
  · exact ⟨a.result.1.trans b.result.1.1.symm, b.result.1.1.trans c.result.1.symm,
      d.result.1⟩
  · intro miss
    have h := input.nested.helper
    rw [miss] at h
    cases e : t.nested.release with
    | none => rfl
    | some _ => rw [e] at h; cases h
  · intro other q again
    have eq := again.claim.initial.symm.trans start.claim.initial
    have page := congrArg (fun z : ClaimDevice.State => z.tags.locals 2) eq
    change TagRun.Cell.scalar q = .scalar p at page
    have otherRun := (ClaimDevice.law q (other.pages q) none false).2.1
    have result := (DeviceCall.Client.outcome otherRun again.attempt).1.1.symm.trans b.result.1.1
    refine ⟨TagRun.Cell.scalar.inj page, ?_⟩
    have injective : ∀ u v, ClaimDevice.bit u = ClaimDevice.bit v → u = v := by
      intro u v h
      cases u <;> cases v <;> first | rfl | cases h
    exact injective _ _ result

end MVCC.ClaimImage
