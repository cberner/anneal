-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TransactionPublish

namespace TransactionReader
open MVCC MVCC.Isolation MVCC.PublicMap MVCC.LiveDriver
open TransactionInsert (file results)
open TransactionCreate (base initial published delivered closed)
open TransactionDirectory (directory)

-- The second reader attaches a table and then drops its transaction.
-- The first reader still owns the version without the directory.
def tx : Handle := ⟨1, .transaction⟩
def table : Handle := ⟨2, .table⟩
def snap : Snapshot Rows := ⟨1, closed, []⟩
def parent : Registration Rows := ⟨snap, [tx]⟩
def both : Registration Rows := ⟨snap, [table, tx]⟩
noncomputable def attached := published.acquire.readers
  (published.acquire.db.readers.attach 1 parent .table)
noncomputable def kept := attached.readers (attached.db.readers.release 1 both tx)
def position := RangeLog.put RangeLog.blank 1 1 none
noncomputable def attach : Item :=
  ⟨published.acquire, delivered, .service (.read (.attach 1 tx table)), attached, delivered⟩
noncomputable def drop : Item :=
  ⟨attached, delivered, .release 1 both tx none, kept, delivered⟩

theorem opened {s : Store} {r : Root} (root : TreeStorage.Holds file.format s r 0
    (some TransactionCreate.view)) : QueryCalls.Opened file s r := by
  have read := (results.orderedTrees.2 file).directory s _ _ _ root
  let args := PublicAnswers.args r
  obtain ⟨raw, call⟩ := (read.2 args).1
  exact ⟨none, 0, _, args, raw, root, call,
    ((read.2 args).2 raw call).trans (TransactionCreate.lookup root)⟩

theorem held : Run file published.acquire delivered [attach, drop] kept delivered
    RangeLog.blank position := by
  have found : Invoke file published.acquire delivered attached delivered
      (.service (.read (.attach 1 tx table))) :=
    ⟨trivial, .read (.attach (g := parent) tx .table rfl (.head _) trivial
      (opened TransactionCreate.stored))⟩
  have released : Invoke file attached delivered kept delivered (.release 1 both tx none) :=
    ⟨rfl, .tail _ (.head _), rfl, rfl, rfl⟩
  exact .snoc (.snoc .nil found (.quiet (by intro h; rcases h with e | e <;> cases e)))
    released .drop

theorem second (ok : FirstWrite.Checked directory file) :
    LiveSnapshot.CanRead file published delivered RangeLog.blank := by
  obtain ⟨_, past⟩ := TransactionCreate.publishedRun ok
  have replay := ((results.liveDriver file).2 _ _ TransactionCreate.ready).2 _ _ _ _ _ past
  exact results.liveSnapshot.1 _ _ _ _ replay.ready (fun _ => rfl)

theorem retained (ok : FirstWrite.Checked directory file) : Ready file kept delivered := by
  have read := second ok
  obtain ⟨stack, calls⟩ := read.1
  have acquired := (read.2 stack calls).ready
  exact (((results.liveDriver file).2 _ _ acquired).2 _ _ _ _ _ held).ready

end TransactionReader
