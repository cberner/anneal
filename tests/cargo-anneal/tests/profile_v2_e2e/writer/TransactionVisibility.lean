-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TransactionDurable

namespace TransactionDurable
open MVCC MVCC.Isolation MVCC.PublicMap MVCC.LiveDriver MVCC.LiveSnapshot
open TransactionInsert (file results)
open TransactionCreate (base initial)
open TransactionFill (owner original changed after selectedRoot)

def Visible (r : Exit) (y : GuardOps.State) :=
  y.db.invalid = (route r).failed ∧ y.base.user = y.current.user ∧
  GuardOps.references y 0 = some 1 ∧
  match r with
  | .disk _ => y.now = 0 ∧ PublicIsolation.bindingAt file y = none
  | _ => y.now = 1 ∧ PublicIsolation.bindingAt file y = some selectedRoot ∧
      y.current.user.data = TransactionChange.rows

theorem visible (r) : Visible r (world r) := by
  cases r with
  | disk => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | scan | done => exact ⟨rfl, rfl, rfl, rfl, TransactionFill.resolved, rfl⟩

noncomputable def history (old : ReaderLive.Stack) (a : DurableLive.Input) (r : Exit) :=
  [entry base initial old] ++ logOf a r

-- Keep the reader of id zero while opening a new one. The successful
-- registration follows the published root even if the epilogue failed.
def Witness :=
  ∀ r, ∃ old cut calls new, let a := input cut calls
    let y := world r
    let t := store r
    Replay file base initial (history old a r ++ [entry y t new]) y.acquire t
      RangeLog.blank RangeLog.blank ∧
    TransactionTimeline.Exercises (history old a r ++ [entry y t new]) y.acquire t ∧
    DurableLive.Derived file changed after a y t [] (route r) ∧
    Visible r y ∧ ReadService.Returns y new (.build true) ∧
    y.acquire.owns 1 y.db.readers.first y.current.user ∧
    y.acquire.owns 0 owner base.current.user ∧
    PhysicalDriver.Protected (api file) y.acquire t base.current.user ∧
    ∀ q b, ¬QueryCalls.Reply file y.acquire.store base.current.user.root q b

theorem room (r) : ReadService.Fits (world r) (.build true) := by
  cases r with
  | disk =>
    change 1 < 18446744073709551615
    decide
  | scan | done =>
    change 0 < 18446744073709551615
    decide

theorem fits (old a r new) : MachineSupply.FitsAll
    (history old a r ++ [entry (world r) (store r) new]) := by
  intro v mem
  simp only [history, logOf, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · change 0 < 18446744073709551615
    decide
  all_goals first | trivial | exact room r

theorem schedule (past : TransactionFill.Filled) (ran : TransactionReplace.check = true) :
    Witness := by
  intro r
  obtain ⟨old, bound⟩ := TransactionCreate.first.1
  have before := TransactionCreate.first.2 old bound
  obtain ⟨cut, calls, run⟩ := published past ran r
  let a := input cut calls
  let y := world r
  let t := store r
  have all := chain before.beginRead run
  obtain ⟨replay, read, join⟩ := results.liveSnapshot.2 _ _ _ _ _ _ _
    TransactionCreate.start all
  obtain ⟨new, ok⟩ := read.1
  have installed := read.2 _ ok
  have seen := replay.each ⟨changed, after, .durable a [] (route r), y, t⟩
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have live : y.acquire.owns 0 owner base.current.user := by
    refine ⟨original, ?_, .head _, rfl⟩
    cases r <;> rfl
  have kept : Keeps file base initial RangeLog.blank (logOf a r ++ [entry y t new])
      y.acquire t RangeLog.blank owner base.current.user :=
    ⟨chain run installed.beginRead, live⟩
  obtain ⟨_, _, _, _, _, _, _, both⟩ := before.result
  have same := both _ _ _ _ _ _ _ _ _ _ _ _ kept kept
  have tested := TransactionTimeline.exercise (chain all installed.beginRead) (fits old a r new)
  refine ⟨old, cut, calls, new, join new ok [] _ _ _ .nil, tested, seen.observed,
    visible r, installed.returns.mpr (room r), ?_, live,
    (LiveSnapshot.Client.held TransactionCreate.first kept).2.1, same.absent rfl⟩
  · refine ⟨⟨y.current.user, [y.db.readers.first]⟩, ?_, .head _, rfl⟩
    cases r <;> rfl

end TransactionDurable
