-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EarlyImageClient
import EarlyDeviceProof
import CommitImageProof
import EarlyCallsProof

namespace MVCC.EarlyImage
open EarlyCalls ReturnCode
open GuardOps (State)

variable {M W : Type} {x : State} {m : Durability} {q : Bool} {n : Nat} {stage : Stage}
  {i : Calls M W}

theorem available (r n) (st : Stage) (ok : st.possible r = true) :
    ∃ t : Option (DeviceCall.Sample EarlyDevice.State), Enter r n st t := by
  cases st with
  | prepare e =>
    obtain ⟨t, ran⟩ := (EarlyDevice.law n r e ok).available
    exact ⟨some t, ran⟩
  | _ => exact ⟨none, trivial⟩

theorem linked {r} {v : Option (DeviceCall.Invocation W EarlyDevice.State)}
    (ok : stage.possible r = true) (h : Enter r n stage v) :
    ∃ t, Linked r n stage v t ∧ UsesWorker r n stage t := by
  cases stage with
  | prepare e =>
    cases v with
    | none => cases h
    | some i =>
      have valid := EarlyDevice.law n r e ok
      obtain ⟨t, used⟩ := valid.records
      exact ⟨some t, valid.bound _ i h t used, used⟩
  | _ =>
    cases v with
    | none => exact ⟨none, trivial, trivial⟩
    | some => cases h

theorem applied (driver : LiveDriver.Law) (h : Started x m q n stage i) :
    ∃ s, Applied x m q n stage i s := by
  obtain ⟨submit, call⟩ := (SubmitImage.law.2 _ _ _ _ _ h.submit).1
  obtain ⟨t, inner, used⟩ := linked h.possible h.worker
  let s : Stack := ⟨submit, t, n⟩
  have bound : Bound (policy q x.db.repair) x.restoredId.isSome stage s := by
    refine ⟨h.possible, ?_, used⟩
    rw [CommitImage.quick, ← CommitImage.earlyRoute m]
    exact call.bound
  have seen := EarlyCalls.seen bound
  refine ⟨s, rfl, call, inner, bound, seen, ?_, ?_⟩
  · exact call.returned.trans (congrArg TagRun.Cell.result seen.invalidated)
  · intro f src offer y out ready service a
    have run : LiveDriver.Invoke f x src y out (.early a stage) := ⟨service, bound⟩
    exact ⟨run, ((driver f).2 _ _ ready).1 _ _ _ run⟩

-- Recover the failure from the primitive reply, before map_err and
-- the conversion to the worker's error type.
def name : Durability → Nat → Option Early
  | .immediate, 7 => some .data
  | .immediate, 15 => some .hold
  | .immediate, 24 => some .oldest
  | .immediate, 31 => some .sweep
  | .immediate, 137 => some .allocated
  | .immediate, 46 => some .system
  | .immediate, 139 => some .delete
  | .immediate, 62 => some .repair
  | .immediate, 69 => some .checksum
  | .deferred, 3 => some .pending
  | .deferred, 15 => some .firstFlush
  | .deferred, 34 => some .store
  | .deferred, 40 => some .secondFlush
  | .deferred, 43 => some .finalize
  | _, _ => none

theorem atSite (e : Early) : name e.mode (EarlyDevice.site e) = some e := by
  cases e <;> rfl

def identify : SubmitCalls.Route → Option (DeviceCall.Invocation W EarlyDevice.State) →
    Option (Nat × Stage)
  | .directory, none => some (0, .directory)
  | .record, none => some (0, .record)
  | .worker mode true, some i => do
    let (pc, _) ← (i.view.read i.input.after).tags.replies.head?
    let e ← name mode pc
    some ((i.view.read i.input.before).left, .prepare e)
  | _, _ => none

theorem exactStage {v : Option (DeviceCall.Invocation W EarlyDevice.State)}
    {r : Repair} (fits : Fits m n stage)
    (ok : stage.possible r = true) (h : Enter r n stage v) :
    identify stage.route v = some (n, stage) := by
  cases stage with
  | prepare e =>
    cases v with
    | none => cases h
    | some i =>
      change DeviceCall.Started (EarlyDevice.request n r e) i at h
      have valid := EarlyDevice.law n r e ok
      obtain ⟨t, used⟩ := valid.records
      have result := (valid.bound _ i h _ used).result
      change EarlyDevice.Failed (EarlyDevice.site e) _ at result
      have initial : (i.view.read i.input.before).left = n :=
        (congrArg EarlyDevice.State.left h.initial).trans fits.1
      simp only [Stage.route, identify, result.2.1, Option.bind_eq_bind, Option.bind_some,
        atSite, initial]
  | record =>
    cases v with
    | none => rw [fits.1]; rfl
    | some => cases h
  | directory =>
    cases v with
    | none => rw [fits]; rfl
    | some => cases h

theorem law (driver : LiveDriver.Law) : Law := by
  constructor
  · intro x m q n stage
    refine ⟨fun ⟨_, h⟩ => ⟨h.count, h.possible⟩, ?_⟩
    rintro ⟨fits, ok⟩
    obtain ⟨caller, call⟩ := SubmitImage.law.1 q x.restoredId.isSome
      (CommitImage.earlyReply m stage)
    obtain ⟨worker, inner⟩ := available _ n stage ok
    exact ⟨⟨caller, worker⟩, fits, ok, call, inner⟩
  intro x m q n stage M W i h
  refine ⟨applied driver h, ?_⟩
  intro mode k a b other
  obtain ⟨same, _, route⟩ := (SubmitImage.law.2 _ _ _ _ _ h.submit).2.2 _ _ _ other.submit
  rw [CommitImage.earlyRoute, CommitImage.earlyRoute] at route
  have first := exactStage h.count h.possible h.worker
  have second := exactStage other.count other.possible other.worker
  rw [route] at second
  have eq := Option.some.inj (second.symm.trans first)
  exact ⟨same, congrArg Prod.fst eq, congrArg Prod.snd eq⟩

end MVCC.EarlyImage
