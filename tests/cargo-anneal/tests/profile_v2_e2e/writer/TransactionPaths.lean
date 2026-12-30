-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TransactionCommit
import TransactionTimeline

namespace TransactionFill
open MVCC MVCC.Isolation MVCC.PublicMap MVCC.LiveDriver MVCC.LiveSnapshot MVCC.Outcome
open TransactionInsert (file results)
open TransactionCreate (base initial)

def owner := base.db.readers.first
def original : Registration Rows := ⟨base.current.user, [owner]⟩

-- The failed barrier leaves version zero exposed. Either late
-- failure exposes version one and the new table and invalidates
-- future writes. Only successful registration pins the old ID.
def StateAt (r : Deferred) (y : GuardOps.State) :=
  y.db.invalid = (DeferredCalls.branch r).failed ∧
  match r with
  | .io => y.now = 0 ∧ PublicIsolation.bindingAt file y = none
  | _ => y.now = 1 ∧ PublicIsolation.bindingAt file y = some selectedRoot ∧
      y.current.user.data = TransactionChange.rows

def ReleaseAt (r : Deferred) (y : GuardOps.State) :=
  let n := if (DeferredCalls.branch r).failed then 0 else 1
  let z := ReleaseLive.released y 0 original owner
  GuardOps.references y 0 = some (n + 1) ∧
  GuardOps.references z 0 = ReaderCounts.present n ∧
  ∃ stack, let op := Record.release 0 original owner (some stack)
    Invoke file y (delivery r) z (delivery r) op ∧ ReleaseLive.Freed stack n 0

noncomputable def history (old : ReaderLive.Stack) (a : DeferredLive.Input) (r : Deferred) :=
  [entry base initial old] ++ logOf a r

def Paths :=
  ∀ r, ∃ old sweep calls, let a := input sweep calls
    let y := a.world changed r
    Replay file base initial (history old a r) y (delivery r) RangeLog.blank RangeLog.blank ∧
    TransactionTimeline.Exercises (history old a r) y (delivery r) ∧
    DeferredLive.Derived file changed after a (delivery r) r ∧
    StateAt r y ∧ ReleaseAt r y ∧
    y.owns 0 owner base.current.user ∧
    PhysicalDriver.Protected (api file) y (delivery r) base.current.user ∧
    ∀ q b, ¬QueryCalls.Reply file y.store base.current.user.root q b

theorem state (sweep calls r) : StateAt r ((input sweep calls).world changed r) := by
  cases r with
  | io => exact ⟨rfl, rfl, rfl⟩
  | lookup => exact ⟨rfl, rfl, resolved, rfl⟩
  | register p => cases p <;> exact ⟨rfl, rfl, resolved, rfl⟩

theorem release (sweep calls r) :
    let y := (input sweep calls).world changed r
    Ready file y (delivery r) → ReleaseAt r y := by
  intro y ok
  have active : y.db.readers.active 0 = some original := by
    cases r with
    | io | lookup => rfl
    | register p => cases p <;> rfl
  have traces := (results.releaseLive file y _ 0 original owner ok.publicState active (.head _)).1
  have last : (Readers.rest original owner).isEmpty = true := rfl
  simp only [ReleaseLive.Traces, last] at traces
  obtain ⟨_, _, _, ⟨stack, log⟩, proved⟩ := traces
  have finish : Invoke file y (delivery r) (ReleaseLive.released y 0 original owner)
      (delivery r) (.release 0 original owner (some stack)) :=
    ⟨active, .head _, rfl, rfl, last, log⟩
  have done := proved _ log
  cases r with
  | io | lookup => exact ⟨rfl, rfl, stack, finish, done⟩
  | register p => cases p <;> exact ⟨rfl, rfl, stack, finish, done⟩

theorem fits (old a r) : MachineSupply.FitsAll (history old a r) := by
  intro v mem
  simp only [history, logOf, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · change 0 < 18446744073709551615
    decide
  all_goals trivial

theorem paths (past : Filled) (ran : TransactionReplace.check = true) : Paths := by
  intro r
  obtain ⟨old, bound⟩ := TransactionCreate.first.1
  have before := TransactionCreate.first.2 old bound
  obtain ⟨sweep, calls, run⟩ := publishedRun past ran r
  let a := input sweep calls
  let y := a.world changed r
  have live : y.owns 0 owner base.current.user := by
    refine ⟨original, ?_, .head _, rfl⟩
    cases r with
    | io | lookup => rfl
    | register p => cases p <;> rfl
  have all := chain before.beginRead run
  have replay := ((results.liveDriver file).2 _ _ ((results.liveDriver file).1 _ _
    TransactionCreate.start)).2 _ _ _ _ _ all
  have seen := replay.each ⟨changed, after, .deferred a r, y, delivery r⟩
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  obtain ⟨_, _, _, _, _, _, _, both⟩ := before.result
  have kept : Keeps file base initial RangeLog.blank (logOf a r) y (delivery r)
      RangeLog.blank owner base.current.user := ⟨run, live⟩
  have same := both _ _ _ _ _ _ _ _ _ _ _ _ kept kept
  refine ⟨old, sweep, calls, replay, TransactionTimeline.exercise all (fits old a r),
    seen.observed, state _ _ _, release _ _ _ replay.ready,
    live, (LiveSnapshot.Client.held TransactionCreate.first kept).2.1, same.absent rfl⟩

end TransactionFill
