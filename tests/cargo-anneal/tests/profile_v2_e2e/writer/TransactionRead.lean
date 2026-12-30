-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TransactionCommit

namespace TransactionRead
open MVCC MVCC.Isolation MVCC.PublicMap MVCC.LiveDriver MVCC.LiveSnapshot
open TransactionInsert (file results row)
open TransactionCreate (base initial closed)
open TransactionFill (input logOf delivered selectedRoot)
open TransactionReader (tx table position)

noncomputable def published := TransactionFill.published false
def snap : Snapshot Rows := ⟨1, closed, TransactionChange.rows⟩
def parent : Registration Rows := ⟨snap, [tx]⟩
def both : Registration Rows := ⟨snap, [table, tx]⟩
noncomputable def attached := published.acquire.readers
  (published.acquire.db.readers.attach 1 parent .table)
noncomputable def kept := attached.readers (attached.db.readers.release 1 both tx)
noncomputable def attach : Item :=
  ⟨published.acquire, delivered, .service (.read (.attach 1 tx table)), attached, delivered⟩
noncomputable def drop : Item :=
  ⟨attached, delivered, .release 1 both tx none, kept, delivered⟩

theorem opened : QueryCalls.Opened file published.store closed := by
  have root := TransactionFill.stored
  have read := (results.orderedTrees.2 file).directory _ _ _ _ root
  let args := PublicAnswers.args closed
  obtain ⟨raw, call⟩ := (read.2 args).1
  exact ⟨selectedRoot, 0, _, args, raw, root, call,
    ((read.2 args).2 raw call).trans TransactionFill.resolved⟩

theorem retained : Keeps file published delivered RangeLog.blank
    [attach, drop] kept delivered position table snap := by
  have found : Invoke file published.acquire delivered attached delivered
      (.service (.read (.attach 1 tx table))) :=
    ⟨trivial, .read (.attach (g := parent) tx .table rfl (.head _) trivial opened)⟩
  have released : Invoke file attached delivered kept delivered (.release 1 both tx none) :=
    ⟨rfl, .tail _ (.head _), rfl, rfl, rfl⟩
  exact ⟨.snoc (.snoc .nil found (.quiet (by intro h; rcases h with e | e <;> cases e)))
    released .drop, ⟨⟨snap, [table]⟩, rfl, .head _, rfl⟩⟩

theorem answers (read : CanRead file published delivered RangeLog.blank) :
    Ask file published kept delivered table position (.point row.key) (.point (some row.value)) ∧
    ∀ reverse, Ask file published kept delivered table position
      (.scan .unbounded .unbounded reverse) (.rows [(row.key, row.value)]) := by
  obtain ⟨stack, proof⟩ := read.1
  obtain ⟨_, _, _, _, _, _, each, _⟩ := (read.2 stack proof).result
  have calls := (each _ _ _ _ _ _ retained).2.2
  have present : (PublicIsolation.bindingAt file published).isSome = true :=
    congrArg Option.isSome TransactionFill.resolved
  constructor
  · exact (calls _ (by change 3 < 2 ^ 63; decide) _).mpr ⟨.inl rfl, present, rfl⟩
  · intro reverse
    apply (calls (.scan .unbounded .unbounded reverse) ⟨trivial, trivial⟩ _).mpr
    exact ⟨.inl rfl, present, by cases reverse <;> rfl⟩

-- Build a new typed Rust cursor from the table after its parent
-- has dropped. A back step on the full range gets the inserted row.
-- A front step must then see exhaustion. The same key supplied as
-- the exclusive upper bound must omit the row even on the first step.
def Cursors :=
  ∃ v, DirectoryMap.rows v = TransactionChange.rows ∧
    ∀ tb, ∃ full empty,
      TypedBounds.Client.Replied file kept.store v .all tb false [true, false] full ∧
      full.map (OrderedCalls.observe file kept.store) =
        [some (some (row.key, row.value)), some none] ∧
      TypedBounds.Client.Replied file kept.store v
        (.between ⟨row.key, by change 3 < 2 ^ 63; decide⟩ ⟨row.key, by change 3 < 2 ^ 63; decide⟩)
        tb false [true, false] empty ∧
      empty.map (OrderedCalls.observe file kept.store) = [some none, some none]

theorem cursors (read : CanRead file published delivered RangeLog.blank) : Cursors := by
  obtain ⟨stack, proof⟩ := read.1
  obtain ⟨_, _, _, v, _, view, _, both⟩ := (read.2 stack proof).result
  have same := both _ _ _ _ _ _ _ _ _ _ _ _ retained retained
  have present : (PublicIsolation.bindingAt file published).isSome = true :=
    congrArg Option.isSome TransactionFill.resolved
  have inputs := (same.calls present).typed.opens
  have rows : DirectoryMap.rows v = TransactionChange.rows := view.2
  refine ⟨v, rows, ?_⟩
  intro tb
  let k : TypedBounds.Slice := ⟨row.key, by change 3 < 2 ^ 63; decide⟩
  obtain ⟨full, ran, got, _⟩ :=
    TypedBounds.Client.replies (inputs .all).1 tb false [true, false]
  obtain ⟨empty, cut, noneLeft, _⟩ :=
    TypedBounds.Client.replies (inputs (.between k k)).1 tb false [true, false]
  rw [rows] at got noneLeft
  exact ⟨full, empty, ran, got, cut, noneLeft⟩

noncomputable def history (old : ReaderLive.Stack) (a : DeferredLive.Input)
    (new : ReaderLive.Stack) :=
  [entry base initial old] ++ logOf a (.register .done) ++
    [entry published delivered new] ++ [attach, drop]

def Witness :=
  ∃ old sweep calls new,
    Replay file base initial (history old (input sweep calls) new) kept delivered
      RangeLog.blank position ∧
    kept.owns 0 base.db.readers.first base.current.user ∧
    kept.owns 1 table snap ∧
    PublicIsolation.bindingAt file published = some selectedRoot ∧
    PhysicalDriver.Protected (api file) kept delivered snap ∧
    Cursors ∧
    Ask file published kept delivered table position (.point row.key) (.point (some row.value)) ∧
    ∀ reverse, Ask file published kept delivered table position
      (.scan .unbounded .unbounded reverse) (.rows [(row.key, row.value)])

theorem schedule (past : TransactionFill.Filled) (ran : TransactionReplace.check = true) :
    Witness := by
  obtain ⟨old, bound⟩ := TransactionCreate.first.1
  have before := TransactionCreate.first.2 old bound
  obtain ⟨sweep, calls, run⟩ := TransactionFill.publishedRun past ran (.register .done)
  have prior : Run file base initial
      ([entry base initial old] ++ logOf (input sweep calls) (.register .done))
      published delivered RangeLog.blank RangeLog.blank := chain before.beginRead run
  obtain ⟨_, read, join⟩ := results.liveSnapshot.2 _ _ _ _ _ _ _ TransactionCreate.start prior
  obtain ⟨new, seen⟩ := read.1
  exact ⟨old, sweep, calls, new, join new seen _ _ _ _ retained.1,
    ⟨⟨base.current.user, [base.db.readers.first]⟩, rfl, .head _, rfl⟩, retained.2,
    TransactionFill.resolved, (LiveSnapshot.Client.held read retained).2.1, cursors read, answers read⟩

end TransactionRead
