-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PostSecond
import PostCallsProof

namespace MVCC.PostImage
open Outcome PostCalls
open MirEvidenceCommitMir (body_afterRelease)

variable {M W C B : Type} {i : Calls M W C B} {ps : List Nat} {b : Bool}
  {a : PostDevice.Action} {s : Stack}

theorem linked (h : Runs ps b a i)
    (order : s.worker.calls.map PostFrames.Visit.page = ps)
    (calls : ∀ v, v ∈ s.worker.calls → TypedCalls.Uses body_afterRelease [0] v.call)
    (path : s.worker.resumed.path = PostDevice.choices a)
    (flag : s.worker.flag = .lit (Slots.bit (PostDevice.answers a).changed)) :
    Linked b a i s := by
  have run := PostDevice.law.2 _ _ _ _ h.2
  refine ⟨run, (AfterRelease.law.2.2 _ _ _ h.1).2 _ order calls, ?_, flag⟩
  rw [path]
  exact congrArg PostDevice.Result.path run.result

theorem changed (next : ReturnCode.After) :
    (PostDevice.answers (.attempt next)).changed = true := by
  cases next <;> rfl

theorem observed {sweep} {calls : Option (Calls M W C B)} {z}
    (h : Started ps sweep calls) (ok : Bound ps sweep z) : Observed ps sweep calls z := by
  cases sweep with
  | off =>
    cases calls <;> cases z <;> first | trivial | cases ok | cases h
  | extract b =>
    cases calls with
    | none => cases h
    | some i =>
      cases z with
      | none => cases ok
      | some z =>
        exact linked h.1 ok.1.order ok.1.callbacks ok.1.path (PostFailure.seen ok.1).flag
  | empty b =>
    cases calls with
    | none => cases h
    | some i =>
      cases z with
      | none => cases ok
      | some z =>
        obtain ⟨rfl, run, _⟩ := h
        have yes := PostFrames.seen ok.1
        exact linked run ok.1.order ok.1.callbacks yes.path yes.flag
  | freed b p rest job =>
    cases calls with
    | none => cases h
    | some i =>
      cases z with
      | none => cases ok
      | some z =>
        obtain ⟨rfl, run, extra⟩ := h
        have yes := PostFrames.seen ok.1
        refine ⟨linked run ok.1.order ok.1.callbacks yes.path ?_, finish extra ok.2⟩
        rw [changed]
        exact yes.flag

theorem law : Law := by
  refine ⟨fun _ _ => ⟨fun ⟨_, h⟩ => (result h).1, start⟩, ?_⟩
  intro M W C B i ps a h
  obtain ⟨eq, order, reply⟩ := result h
  have complete : ∀ z, Bound ps a z → Applied ps a i z :=
    fun _ ok => ⟨eq, ok, PostCalls.seen ok, observed h ok⟩
  obtain ⟨s, valid⟩ := PostCalls.available ps a
  refine ⟨⟨s, complete _ valid⟩, complete, ?_⟩
  intro qs other t
  obtain ⟨_, batch, answer⟩ := result t
  refine ⟨AfterRelease.unique order batch, ?_⟩
  have injective : ∀ u v : Option Bool,
      u.map TagRun.Cell.result = v.map TagRun.Cell.result → u = v := by
    intro u v same
    cases u <;> cases v <;> first | rfl | contradiction | skip
    exact congrArg some (TagRun.Cell.result.inj (Option.some.inj same))
  exact injective _ _ (answer.symm.trans reply)

end MVCC.PostImage
