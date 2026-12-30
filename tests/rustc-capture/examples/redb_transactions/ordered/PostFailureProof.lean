-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PostFailureClient
import PostFramesProof
import PostProof

namespace MVCC.PostFailure
open TypedCalls
open PostFrames (Stack Cut enter resume Fired join)
open MirView (State)

def cut (bounded : Bool) : Cut :=
  match enter bounded with
  | .stopped _ log env => ⟨log, env⟩
  | _ => ⟨.start, .input⟩

def finish (c : Cut) (value : Flow.Value) : Call :=
  match resume c.env value [1, 1] with
  | .returned log env => ⟨log, env⟩
  | _ => ⟨.start, .input⟩

def splitAtCall (before : Flow.Step) (dirty : Bool) :=
  match before with
  | .done log env =>
    let flag := Flow.Value.lit (Slots.bit dirty)
    (Flow.resume CommitMir.epilogue none (.next 16 (Flow.put env 22 flag) [1, 1] id)).map
      (fun events => log.dropLast ++ events)
  | _ => none

theorem joined {c : Cut} {t : Call} {b dirty : Bool}
    (beginAt : enter b = .stopped 16 c.log c.env)
    (ran : resume c.env (.lit (Slots.bit dirty)) [1, 1] = t.exit) :
    ReturnCode.extractError b = some (join c t.events) := by
  have first := Links.law.allCommitMir.link_epilogue.all (some 16)
    (MirView.entry 0 [Slots.bit b])
  unfold enter at beginAt
  rw [beginAt] at first
  have rest := (Links.law.allCommitMir.link_epilogue.all none _).symm.trans
    (congrArg MirView.view ran)
  have eq : ReturnCode.extractError b = splitAtCall
      (Flow.run CommitMir.epilogue (some 16) (.next 0 .input [Slots.bit b] id)) dirty := by
    cases b <;> cases dirty <;> rfl
  change Flow.Step.done (MirView.observe c.log [.stopped 16]) c.env =
    Flow.run CommitMir.epilogue (some 16) (.next 0 .input [Slots.bit b] id) at first
  change Flow.run CommitMir.epilogue none
    (.next 16 (Flow.put c.env 22 (.lit (Slots.bit dirty))) [1, 1] id) =
    .done t.events t.state at rest
  rw [eq, ← first, splitAtCall, Flow.resume, rest]
  rfl

theorem complete (b dirty : Bool) :
    let c := cut b
    let flag := Flow.Value.lit (Slots.bit dirty)
    let t := finish c flag
    enter b = .stopped 16 c.log c.env ∧ c.env 22 = .lit 0 ∧
      t.path = [1, 1] ∧ resume c.env flag [1, 1] = t.exit ∧
      ReturnCode.extractError b = some (join c t.events) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases b <;> rfl
  · cases b <;> rfl
  · cases b <;> cases dirty <;> rfl
  · cases b <;> cases dirty <;> rfl
  · apply joined (dirty := dirty)
    · cases b <;> rfl
    · cases b <;> cases dirty <;> rfl

variable {b : Bool} {pages : List Nat} {s : Stack}

theorem flag (beginAt : enter b = .stopped 16 s.before.log s.before.env)
    (order : s.calls.map PostFrames.Visit.page = pages)
    (events : ∀ v, v ∈ s.calls → Fired v) :
    s.flag = .lit (Slots.bit (!pages.isEmpty)) := by
  obtain ⟨_, cutOk, zero⟩ := PostFrames.start b
  rw [Stack.flag, PostFrames.set _ events,
    (State.stopped.inj (beginAt.symm.trans cutOk)).2.2, zero, ← order]
  cases s.calls <;> rfl

theorem available (b pages) : ∃ s, Bound b pages s := by
  obtain ⟨vs, order, used⟩ := PostFrames.callbacks pages
  obtain ⟨enterOk, _, path, ran, _⟩ := complete b (!pages.isEmpty)
  let s : Stack := ⟨cut b, vs, finish (cut b) (.lit (Slots.bit (!pages.isEmpty)))⟩
  have eq := flag (s := s) enterOk order (fun _ m => PostFrames.fired (used _ m))
  refine ⟨s, enterOk, order, used, path, ?_⟩
  rw [eq, show s.resumed.path = [1, 1] from path]
  exact ran

theorem seen (ok : Bound b pages s) : Seen b pages s := by
  have events : ∀ v, v ∈ s.calls → Fired v := fun _ m => PostFrames.fired (ok.callbacks _ m)
  have eq := flag ok.cut ok.order events
  obtain ⟨entered, _, _, expected, log⟩ := complete b (!pages.isEmpty)
  have cuts := State.stopped.inj (ok.cut.symm.trans entered)
  have ran := ok.run
  rw [ok.path, eq, cuts.2.2] at ran
  have result := State.returned.inj (ran.symm.trans expected)
  have exactLog : ReturnCode.extractError b = some s.events := by
    rw [Stack.events, Call.events, cuts.2.1, result.1, result.2]
    exact log
  have reply := (ReturnCode.postLaw.2.2.2 b).2.1
  rw [exactLog, Option.bind_some] at reply
  exact ⟨events, eq, exactLog, reply⟩

theorem law : Law := fun b ps => ⟨available b ps, fun _ => seen⟩

end MVCC.PostFailure
