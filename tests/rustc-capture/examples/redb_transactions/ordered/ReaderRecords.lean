-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderLiveClient
import CallRecords
import ReleaseLiveProof

namespace MVCC.ReaderLive
open TypedCalls MirEvidenceTxReadMir GuardOps

theorem entry (failed : Bool) : Runs body_beginRead [Slots.bit failed] ∧
    Runs body_allocateRead [Slots.bit failed] := by
  exact ⟨records Links.law.allTxReadMir.link_beginRead (by cases failed <;> rfl),
    records Links.law.allTxReadMir.link_allocateRead (by cases failed <;> rfl)⟩

theorem selection (pending : Bool) :
    Runs body_latestSlot [Slots.bit pending] ∧ Runs (slotBody pending) [] := by
  refine ⟨records Links.law.allTxReadMir.link_latestSlot (by cases pending <;> rfl), ?_⟩
  cases pending with
  | false => exact records Links.law.allTxReadMir.link_primarySlot rfl
  | true => exact records Links.law.allTxReadMir.link_secondarySlot rfl

theorem opening (root : Root) (ok : Bool) :
    Runs body_newRead [] ∧ Runs body_transaction [Slots.bit (!ok)] ∧
    Runs body_tableTree [Slots.bit (!ok)] ∧ Runs body_btree (loadPath root ok) := by
  exact ⟨records Links.law.allTxReadMir.link_newRead rfl,
    records Links.law.allTxReadMir.link_transaction (by cases ok <;> rfl),
    records Links.law.allTxReadMir.link_tableTree (by cases ok <;> rfl),
    records Links.law.allTxReadMir.link_btree (by cases root <;> cases ok <;> rfl)⟩

theorem unwind (x : State) (ok : Bool) :
    (∃ u, Unwind x ok u) ∧ ∀ u, Unwind x ok u → Cleanup x ok u := by
  cases ok with
  | true =>
    refine ⟨⟨none, trivial⟩, ?_⟩
    intro u
    cases u <;> exact fun h => h
  | false =>
    obtain ⟨⟨t, run⟩, visible⟩ := ReleaseLive.release (count x) (persistent x)
    refine ⟨⟨some t, run⟩, ?_⟩
    intro u
    cases u with
    | none => exact fun h => h
    | some t => exact visible t

theorem build (x : State) (ok : Bool) (possible : Possible x (.build ok)) :
    ∃ t, Loaded x t ok := by
  obtain ⟨snapshot, seen⟩ :=
    issue Links.law.allTxReadMir.link_snapshot ReadCode.snapshotPaths.1
  obtain ⟨⟨⟨latest, choose⟩, _⟩, ⟨slot, selected⟩, _⟩ := selection x.db.header.pending
  obtain ⟨pin, used⟩ := (ReaderFrames.law.2.2.1 (count x) (persistent x)).1
  obtain ⟨⟨⟨guard, own⟩, _⟩, ⟨⟨transaction, tx⟩, _⟩,
    ⟨⟨directory, table⟩, _⟩, ⟨tree, read⟩, _⟩ := opening x.current.user.root ok
  obtain ⟨cleanup, free⟩ := (unwind x ok).1
  exact ⟨⟨snapshot, latest, slot, pin, guard, transaction, directory, tree, cleanup⟩,
    possible, seen, choose, selected, used, own, tx, table, read, free⟩

theorem available (x : State) (a : Attempt) (possible : Possible x a) :
    ∃ s, Bound x s a := by
  obtain ⟨⟨⟨outer, issued⟩, _⟩, ⟨allocated, used⟩, _⟩ := entry (failure a)
  have present : (Flow.trace TxReadMir.registerRead (path a)).isSome = true := by
    cases a with
    | early f => cases f <;> rfl
    | build => rfl
  obtain ⟨register, step⟩ := (records Links.law.allTxReadMir.link_registerRead present).1
  have more : ∃ stage, Nested x stage a := by
    cases a with
    | build ok =>
      obtain ⟨t, run⟩ := build x ok possible
      exact ⟨.build t, run⟩
    | early f =>
      cases f with
      | header | lock => cases possible
      | tracker => exact ⟨.tracker, trivial⟩
      | snapshot =>
        obtain ⟨t, run⟩ := issue Links.law.allTxReadMir.link_snapshot ReadCode.snapshotPaths.2
        exact ⟨.state t, run⟩
  obtain ⟨stage, nested⟩ := more
  exact ⟨⟨outer, allocated, register, stage⟩, issued, used, step, nested⟩

end MVCC.ReaderLive
