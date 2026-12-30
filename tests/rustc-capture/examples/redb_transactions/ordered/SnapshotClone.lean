-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SnapshotChecks

namespace MVCC.SnapshotClone
open Isolation PublicMap SnapshotPages SnapshotDatabase SnapshotHandles SnapshotChecks
open SnapshotSchedule (file)
open PublicDriver (Invoke Run)
open PublicSnapshot (Acquisition Survives)
open RangeLog (blank put)

-- Clone after taking the largest key. Both owners can still take
-- the smallest key, even after the other owner has already taken it.
def copy : Handle := ⟨5, .ownedRange⟩
def tail : Take := .row .unbounded .unbounded false [true] false ([1], [])

def before : Registration Rows := ⟨rows, [value, key, iter]⟩
def twins : Registration Rows := ⟨rows, copy :: before.users⟩
def extras : Registration Rows := ⟨rows, ⟨7, .value⟩ :: ⟨6, .value⟩ :: twins.users⟩
noncomputable def together := pair.readers (pair.db.readers.attach 0 before .ownedRange)
noncomputable def ahead := together.collect 0 twins tail.output
noncomputable def joint := ahead.collect 0 extras tail.output

def copied := put readOnce 0 copy.name (some pushed)
def second := pushed.push false ([1], [])
def original := put copied 0 iter.name (some second)
def consumed := put original 0 copy.name (some second)
noncomputable def log : PublicIsolation.Steps :=
  backLog ++ [firstStep, .client (.read (.attach 0 iter copy)),
    .client (.read (.owned 0 iter tail)), .client (.read (.owned 0 copy tail))]

theorem nextItem (start : Acquisition file world service blank) :
    QueryCalls.Yield file cancel.store rows.root tail :=
  SnapshotChecks.yielded start [true] false _ rfl

theorem shared (start : Acquisition file world service blank) :
    Survives file world service log joint service copy rows blank consumed := by
  have attach : Invoke file pair service (.client (.read (.attach 0 iter copy)))
      together service :=
    .read (.attach (g := before) iter .ownedRange rfl (.tail _ (.tail _ (.head _)))
      trivial trivial)
  have child : RangeLog.Tick readOnce (.read (.attach 0 iter copy)) copied :=
    .copy (p := pushed) rfl (.inr rfl) rfl rfl
  have run := (takeFirst start).snoc attach child
  have originalItem : Invoke file together service (.client (.read (.owned 0 iter tail)))
      ahead service :=
    .read (.owned (g := twins) iter tail rfl (.tail _ (.tail _ (.tail _ (.head _))))
      rfl (nextItem start))
  have parent : RangeLog.Tick copied (.read (.owned 0 iter tail)) original :=
    .row (p := pushed) false _ rfl rfl rfl rfl
  have copyItem : Invoke file ahead service (.client (.read (.owned 0 copy tail)))
      joint service :=
    .read (.owned (g := extras) copy tail rfl (.tail _ (.tail _ (.head _)))
      rfl (nextItem start))
  have last : RangeLog.Tick original (.read (.owned 0 copy tail)) consumed :=
    .row (p := pushed) false _ rfl rfl rfl rfl
  exact ⟨(run.snoc originalItem parent).snoc copyItem last,
    ⟨⟨rows, ⟨9, .value⟩ :: ⟨8, .value⟩ :: extras.users⟩, rfl,
      .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), rfl⟩⟩

theorem notReset {d} :
    ¬RangeLog.Tick copied (.read (.owned 0 copy pick)) d := by
  unfold pick
  exact RangeLog.Client.stale (p := pushed) rfl (fun h => by cases h)

end MVCC.SnapshotClone
