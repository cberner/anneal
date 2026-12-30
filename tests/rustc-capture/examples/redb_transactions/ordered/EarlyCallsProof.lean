-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EarlyRecords
import SubmitRunProof

namespace MVCC.EarlyCalls
open TypedCalls ReturnCode

theorem target {log mode failed invalid}
    (got : answer log = some (mode, failed, invalid)) : CommitCode.target log = mode := by
  unfold answer at got
  obtain ⟨err, start⟩ := TypedCalls.bind got
  rw [start, Option.bind_some] at got
  obtain ⟨_, done⟩ := mapped got
  rw [done, Option.map_some] at got
  exact congrArg Prod.fst (Option.some.inj got)

theorem decodeWorker {r quick restore e} {s : Stack}
    (caller : SubmitCalls.Seen quick restore (Stage.prepare e).route s.submit)
    (got : Stopped r s.turns (.prepare e) s.worker) : decode s = some (.prepare e) := by
  cases call : s.worker with
  | none => rw [call] at got; cases got
  | some t =>
    rw [call] at got
    obtain ⟨n, lastAt, siteAt⟩ := verified got
    rw [decode, call, Option.map_some, Option.getD_some, lastAt, target caller.reply]
    exact siteAt

theorem decoded {r quick restore stage} {s : Stack}
    (caller : SubmitCalls.Seen quick restore stage.route s.submit)
    (got : Stopped r s.turns stage s.worker) : decode s = some stage := by
  have log := caller.callee.symm
  have route := CommitCode.dispatch.2.2 quick restore
  cases stage with
  | prepare e => exact decodeWorker caller got
  | directory =>
    cases call : s.worker with
    | some => rw [call] at got; cases got
    | none =>
      rw [decode, call, Option.some.inj (log.trans route.1)]
      cases quick <;> cases restore <;> rfl
  | record =>
    cases call : s.worker with
    | some => rw [call] at got; cases got
    | none =>
      rw [decode, call, Option.some.inj (log.trans route.2.1)]
      cases quick <;> cases restore <;> rfl

theorem seen {r restore stage s} (ok : Bound r restore stage s) : Seen r restore stage s := by
  have submit := SubmitCalls.seen ok.submit
  have failed : stage.route.failed = true := by cases stage <;> rfl
  exact ⟨submit, SubmitRun.selected.mp ok.submit, stopped ok, decoded submit (stopped ok),
    submit.store.trans failed⟩

theorem law : Law := by
  intro r restore stage
  refine ⟨fun n => ⟨available restore n, ?_⟩, fun _ => seen⟩
  intro possible
  obtain ⟨_, used, _⟩ := possible
  exact used.possible

end MVCC.EarlyCalls
