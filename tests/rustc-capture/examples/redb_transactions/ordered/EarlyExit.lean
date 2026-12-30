-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EarlyTurnsClient
import WorkerLoop

namespace MVCC.EarlyTurns
open Flow TypedCalls ReturnCode MirView TypedSteps WorkerLoop

def Site.result (a : Site) :=
  [errorExit a.ret a.test, Event.returned (.result a.ret)]

def seen (e : Early) := (failure e).result

theorem found {t : Call} {a : Site} {xs : List Event}
    (events : t.events.filter watch = xs ++ a.stop) :
    tried a.test a.source ∈ t.events ∧ arm a.test 1 ∈ t.events ∧
      errorExit a.ret a.test ∈ t.events := by
  have inside (v) (h : v ∈ a.stop) : v ∈ t.events := by
    have mem := List.mem_append_right xs h
    rw [← events] at mem
    exact (List.mem_filter.mp mem).1
  exact ⟨inside _ (.head _), inside _ (.tail _ (.head _)),
    inside _ (.tail _ (.tail _ (.head _)))⟩

theorem exit {t : Call} {a : Site} {xs}
    (out : t.events.filter WorkerTrace.keep = a.result)
    (events : t.events.filter watch = xs ++ a.stop) :
    inspect t.events = some before ∧ residual t.events a.source a.test a.ret = true := by
  obtain ⟨test, branch, fail⟩ := found events
  have last : t.events.getLast? = some (.returned (.result a.ret)) := by
    rw [← WorkerTrace.last, out]
    rfl
  have brokeAt : broke t.events a.test = true := by
    rw [broke, Bool.and_eq_true]
    exact ⟨List.any_eq_true.mpr ⟨_, test, beq_self_eq_true _⟩,
      List.any_eq_true.mpr ⟨_, branch, beq_self_eq_true _⟩⟩
  have failed : reply t.events = some true := by
    rw [reply, last]
    apply ite_eq_left
    apply List.any_eq_true.mpr
    refine ⟨_, fail, ?_⟩
    change (a.ret == a.ret && broke t.events a.test) = true
    rw [brokeAt, beq_self_eq_true]
    rfl
  constructor
  · unfold inspect
    rw [failed, ← WorkerTrace.receiver (name := PublishMir.publish.path) rfl,
      ← WorkerTrace.receiver (name := PublishMir.barrier.path) rfl,
      ← WorkerTrace.receiver (name := CommitMir.epilogue.path) rfl,
      ← WorkerTrace.receiver (name := StartMir.reserve.path) rfl, out]
    rfl
  · rw [residual, last, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨List.any_eq_true.mpr ⟨_, test, ?_⟩, List.any_eq_true.mpr ⟨_, fail, ?_⟩⟩,
      beq_self_eq_true _⟩
    · change (a.test == a.test && a.source == a.source) = true
      rw [beq_self_eq_true, beq_self_eq_true]
      rfl
    · change (a.ret == a.ret && a.test == a.test) = true
      rw [beq_self_eq_true, beq_self_eq_true]
      rfl

theorem append (chunk : List Event) (n : Nat) (xs ys : List Event) :
    repeatBefore chunk n (xs ++ ys) = repeatBefore chunk n xs ++ ys := by
  induction n with
  | zero => rfl
  | succ n ih => rw [repeatBefore, ih, repeatBefore, List.append_assoc]

theorem finish (n r e) : ∃ xs, calls n r e = xs ++ (failure e).stop := by
  cases e <;> unfold calls <;> dsimp only
  all_goals first
    | exact ⟨_, rfl⟩
    | rw [append]; exact ⟨_, rfl⟩
    | rw [append, ← List.append_assoc]; exact ⟨_, rfl⟩

theorem classified {n r e} {t : Call}
    (out : t.events.filter WorkerTrace.keep = seen e)
    (events : t.events.filter watch = calls n r e) :
    inspect t.events = some before ∧ e.checked t.events = true := by
  obtain ⟨xs, eq⟩ := finish n r e
  have checked := exit out (events.trans eq)
  cases e <;> exact checked

theorem halted {b s env jobs} {log : Trail} (e : Early) (n : Nat)
    (done : blocks b n s = .returned log env)
    (result : env 0 = .result (failure e).ret)
    (markers : Has WorkerTrace.keep log [errorExit (failure e).ret (failure e).test])
    (record : Has watch log jobs) :
    Ends b watch s (seen e) jobs :=
  stop n done result rfl markers record

end MVCC.EarlyTurns
