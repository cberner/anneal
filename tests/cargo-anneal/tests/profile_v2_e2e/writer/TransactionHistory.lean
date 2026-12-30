-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TransactionAbort

namespace TransactionHistory
open MVCC MVCC.Isolation MVCC.PublicMap MVCC.LiveDriver MVCC.LiveSnapshot
open TransactionInsert (file results row)
open TransactionDirectory (directory)
open TransactionCreate (base initial published delivered prefixOf)
open TransactionReader (snap position table)
open TransactionChange (past cancelled changed after final cancel abort)

noncomputable def ending (stack : CancelCalls.Stack) : List Item :=
  past ++ [⟨changed, after, .cancel (cancel stack) abort, cancelled, final⟩]

noncomputable def history (old : ReaderLive.Stack) (commit : DeferredLive.Input)
    (reader : ReaderLive.Stack) (stack : CancelCalls.Stack) :=
  [entry base initial old] ++ prefixOf commit ++
    [entry published delivered reader] ++ ending stack

-- Both readers survive. One acquired the directory before creation.
-- The other opened the table before the first insertion. Ask the
-- latter reader after abort for the key and for both scan directions.
def Witness :=
  ∃ old commit reader stack,
    Replay file base initial (history old commit reader stack) cancelled final
      RangeLog.blank position ∧
    CancelLive.Returned changed cancelled (cancel stack) abort ∧
    cancelled.store 1 = none ∧
    cancelled.owns 0 base.db.readers.first base.current.user ∧
    PublicIsolation.bindingAt file base = none ∧
    (∀ q b, ¬QueryCalls.Reply file cancelled.store base.current.user.root q b) ∧
    cancelled.owns 1 table snap ∧
    PublicIsolation.bindingAt file published = some none ∧
    PhysicalDriver.Protected (api file) cancelled final snap ∧
    PublicSnapshot.SameReads file published none changed cancelled snap snap ∧
    Ask file published cancelled final table position (.point row.key) (.point none) ∧
    ∀ reverse, Ask file published cancelled final table position
      (.scan .unbounded .unbounded reverse) (.rows [])

theorem schedule (dir : FirstWrite.Checked directory file)
    (ok : FirstWrite.Checked row file) : Witness := by
  obtain ⟨old, bound⟩ := TransactionCreate.first.1
  have before := TransactionCreate.first.2 old bound
  obtain ⟨commit, issued⟩ := TransactionCreate.publishedRun dir
  have read := TransactionReader.second dir
  obtain ⟨reader, bound2⟩ := read.1
  have second := read.2 reader bound2
  obtain ⟨stack, keep, retired, gone⟩ := TransactionChange.rollback dir ok
  have run := chain (chain issued second.beginRead) keep.1
  have live : cancelled.owns 0 base.db.readers.first base.current.user :=
    ⟨⟨base.current.user, [base.db.readers.first]⟩, rfl, .head _, rfl⟩
  obtain ⟨_, _, _, _, _, _, _, originally⟩ := before.result
  have retained := originally _ _ _ _ _ _ _ _ _ _ _ _ ⟨run, live⟩ ⟨run, live⟩
  have all := chain before.beginRead run
  have replay := ((results.liveDriver file).2 _ _ ((results.liveDriver file).1 _ _
    TransactionCreate.start)).2 _ _ _ _ _ all
  obtain ⟨_, _, _, _, _, _, each, both⟩ := second.result
  have same := both _ _ _ _ _ _ _ _ _ _ _ _ (TransactionChange.before dir ok) keep
  have empty := same.cleared TransactionCreate.resolved
  have calls := (each _ _ _ _ _ _ keep).2.2
  have present : (PublicIsolation.bindingAt file published).isSome = true :=
    congrArg Option.isSome TransactionCreate.resolved
  refine ⟨old, commit, reader, stack, replay, retired, gone, live, rfl, retained.absent rfl,
    keep.2, TransactionCreate.resolved, (LiveSnapshot.Client.held read keep).2.1,
    empty.1 ▸ same, ?_, ?_⟩
  · exact (calls _ (by change 3 < 2 ^ 63; decide) _).mpr ⟨.inl rfl, present, rfl⟩
  · intro reverse
    apply (calls (.scan .unbounded .unbounded reverse) ⟨trivial, trivial⟩ _).mpr
    exact ⟨.inl rfl, present, by cases reverse <;> rfl⟩

end TransactionHistory
