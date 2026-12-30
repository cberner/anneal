-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TransactionDrain

namespace TransactionDurable
open MVCC MVCC.Isolation MVCC.PublicMap MVCC.Reclaim MVCC.LiveDriver
open TransactionInsert (file results)
open TransactionCreate (number closed base initial)
open TransactionFill

-- Keep the directory replacement, dirty pages and reader constant.
-- Compare every failure before publication with a failure opening
-- the scan after publication. Neither path has run a callback.
inductive Exit where
  | disk (fault : PublishRun.Fault)
  | scan
  | done

def policy : Outcome.Policy := ⟨none, false, false, by intro h; cases h⟩

def route : Exit → DurableCalls.Path
  | .disk fault => .disk fault
  | .scan => .write policy (.extract false)
  | .done => .write policy (.empty false)

noncomputable def world : Exit → GuardOps.State
  | .disk _ => discardAfter flushed (batch.close finished) (.before .immediate)
      batch.finalWork.disk batch.processed
  | .scan => Driver.interrupted primary primary.work
  | .done => primary

def store : Exit → ServiceOps.State
  | .disk _ => shut
  | .scan | .done => handed

theorem action (cut calls r) :
    DurableLive.Service file changed (input cut calls) [] (route r) (world r) (store r) := by
  have fits : MVCC.fits (fresh primary.db) := by
    change 2 < 18446744073709551616
    decide
  have drain : DirectDrain.Return flushed finished (.normal .immediate)
      batch false shut recorded handed := .done
  cases r with
  | disk fault => exact .disk fault
  | scan =>
    exact .write policy drain fits (.interrupted (ids := []) 0 empty rfl (.start [] rfl))
  | done =>
    have read : NativeSweep.later primary.window (Cutoff.purge flushed.tracker.saves) [] =
        some ([], []) := rfl
    exact .write policy drain fits (.scanned empty read (.idle [] .flush))

theorem commit (past : Filled) (ran : TransactionReplace.check = true) (r : Exit) :
    ∃ cut calls, Invoke file changed after (world r) (store r)
      (.durable (input cut calls) [] (route r)) := by
  obtain ⟨cut, batchOK⟩ := full
  obtain ⟨calls, log⟩ := DurableCalls.available ⟨[], []⟩
    (ReturnCode.policy false false) false [] (route r)
  exact ⟨cut, calls, close past ran, batchOK, ⟨rfl, rfl⟩, action cut calls r, log⟩

noncomputable def logOf (a : DurableLive.Input) (r : Exit) : List Item :=
  [TransactionCreate.beginWrite, TransactionCreate.create, insert,
    ⟨changed, after, .durable a [] (route r), world r, store r⟩]

theorem published (past : Filled) (ran : TransactionReplace.check = true) (r : Exit) :
    ∃ cut calls, Run file TransactionCreate.opened initial (logOf (input cut calls) r)
      (world r) (store r) RangeLog.blank RangeLog.blank := by
  obtain ⟨cut, calls, op⟩ := commit past ran r
  exact ⟨cut, calls, .snoc past op (.quiet trivial)⟩

end TransactionDurable
