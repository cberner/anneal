-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DurableCallsClient
import PublishRunProof
import DurableTurnsProof
import PostCallsProof

namespace MVCC.DurableCalls
open TypedCalls Outcome ReturnCode

theorem memory (r : Repair) (p : Path) :
    ∃ t, Uses MirEvidencePublishMir.body_publish (p.memory r.quick) t := by
  have frames := HeaderFrames.law Unit (initialDB ()).header (latest (initialDB ()).header)
  cases p with
  | disk e => exact (PublishRun.unchanged (e.effective r.quick) Unit (initialDB ()).header
      (latest (initialDB ()).header)).1
  | write cfg _ => exact (frames.2.2 cfg r.quick).1

theorem worker {batch r p s} {restore released} (op : Bound batch r restore released p s) :
    DurableTurns.Calls batch p.io p.reply s.durable ∧
    inspect s.durable.events = some (result p) := by
  have seen := (DurableTurns.law _ _ _ _).2 _ op.worker
  cases p <;> exact seen

theorem available (batch r restore released p) : ∃ s, Bound batch r restore released p s := by
  obtain ⟨t, calls⟩ := SubmitCalls.available r.quick restore (.worker .immediate p.failed)
  obtain ⟨job, valid⟩ := (DurableTurns.law batch r p.io p.reply).1
  obtain ⟨header, ok⟩ := memory r p
  obtain ⟨post, used⟩ := PostCalls.available released p.post
  exact ⟨⟨t, job, header, post⟩, ok, used, valid, calls⟩

theorem failed (p : Path) : p.failed = Writers.invalidate p.request.expected := by
  cases p with
  | disk => rfl
  | write _ sweep =>
    cases sweep with
    | freed _ _ _ job =>
      cases job with
      | save _ io _ _ => cases io <;> rfl
      | _ => rfl
    | _ => rfl

variable {batch : DurableTurns.Batch} {r : Repair} {restore : Bool} {released : List Nat} {p : Path} {s : Stack}

theorem reply (op : Bound batch r restore released p s) :
    Flow.reply s.publish.events = some p.io := by
  have frames := HeaderFrames.law Unit (initialDB ()).header (latest (initialDB ()).header)
  cases p with
  | disk e => exact ((PublishRun.unchanged (e.effective r.quick) Unit (initialDB ()).header
      (latest (initialDB ()).header)).2 _ op.memory).1
  | write cfg _ => exact ((frames.2.2 cfg r.quick).2 _ op.memory).1

theorem decision (op : Bound batch r restore released p s) :
    projected s = some (p.io, PostCalls.report p.post, result p) := by
  have inspected := (worker op).2
  rw [projected, reply op, Option.bind_some, (PostCalls.seen op.post).1,
    Option.bind_some, inspected]
  rfl

end MVCC.DurableCalls
