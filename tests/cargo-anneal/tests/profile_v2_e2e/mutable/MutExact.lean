-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutHistorySpec
import MutSearch

namespace MutCursor
open Spec

variable {a : Profile} {i j : Image} {s t : State} {l r u v : List Entry}
  {reply : Reply} {z : Storage a} {d : Side} {req : Request}

def Effect (before after : List Entry) (edit : Edit) :=
  after.length + edit.removes = before.length + edit.adds ∧
  ∀ key, lookup key after = edit.apply key (lookup key before)

private theorem unchanged (rows : List Entry) : Effect rows rows .skip :=
  ⟨rfl, fun _ => rfl⟩

private theorem same_rows {allow pos out next log}
    (seen : Seen a i allow true d pos l r out next u v log) :
    l ++ r = u ++ v := by
  cases seen with
  | endTree => rfl
  | row _ _ _ take =>
    rw [ite_eq_left rfl, ite_eq_left rfl]
    cases take <;> rw [List.append_assoc] <;> rfl

theorem Changed.effect {erase}
    (change : Changed z i s l r d erase j t u v reply) :
    Effect (l ++ r) (u ++ v) reply.edit := by
  cases change with
  | moved _ seen =>
    rw [same_rows seen]
    exact unchanged _
  | exhausted => exact unchanged _
  | removed here _ _ _ _ erased =>
    rw [← here.path.rows, ← erased.2.1]
    exact ⟨erased.2.2.1, erased.2.2.2.2.1⟩

theorem Call.effect (call : Call z i s l r req j t u v reply) :
    Effect (l ++ r) (u ++ v) reply.edit := by
  have answer := call.answer
  cases req with
  | peek =>
    obtain ⟨_, rfl, rfl, noEdit, _⟩ := answer
    rw [noEdit]
    exact unchanged _
  | change => exact Changed.effect answer
  | insert =>
    obtain ⟨_, law, accepted | rejected⟩ := answer
    · rw [accepted.2]
      obtain ⟨_, length, _, update⟩ := law.2.2.2 accepted.1
      exact ⟨length, update⟩
    · obtain ⟨rfl, rfl⟩ := law.2.2.1 rejected.1
      rw [rejected.2]
      exact unchanged _

-- Count removals on the left to avoid truncated subtraction. The map
-- equation applies this edit to the old value before replaying the
-- remaining replies, including any later edit of the same key.
theorem Effect.step {before middle after replies}
    (first : Effect before middle reply.edit) (rest : Exact middle after replies) :
    Exact before after (reply :: replies) := by
  constructor
  · rw [tally, tally, Nat.add_comm reply.edit.removes, ← Nat.add_assoc, rest.1,
      Nat.add_right_comm, first.1, Nat.add_assoc]
  · intro key
    rw [rest.2, first.2, replay]

theorem exactlyOnce : ExactlyOnce := by
  intro a i s l r plan j t u v replies history
  have exactMap : replies.length = plan.length ∧ Exact (l ++ r) (u ++ v) replies := by
    induction history with
    | done => exact ⟨rfl, rfl, fun _ => rfl⟩
    | step call _ ih =>
      exact ⟨congrArg Nat.succ ih.1, call.effect.step ih.2⟩
  refine ⟨exactMap.1, exactMap.2, ?_⟩
  intro last failed k closed
  rw [closed.rows]
  exact exactMap.2

end MutCursor
