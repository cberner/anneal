-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TransactionLoaded

namespace TransactionFill
open MVCC MVCC.Isolation MVCC.PublicMap MVCC.LiveDriver MVCC.Reclaim MVCC.Outcome
open TransactionInsert (file results)
open TransactionCreate (number closed)

def shut := NativePrepare.shut alloc after
noncomputable def raw :=
  { Schedule.flush work (fun _ => false) with present := QueueIndex.present [] }
noncomputable def batch := index.label raw
noncomputable def published (failed : Bool) :=
  install flushed finished (.normal .deferred) batch failed
def delivered := DirectDrain.hand shut 1 (.normal .deferred) recorded

theorem full : ∃ log,
    FlushPages.Batch file flushed finished shut selectedRoot .deferred index raw shut log :=
  TransactionCreate.fresh loaded rfl rfl rfl rfl (fun _ => rfl) rfl rfl

theorem registered (failed : Bool) :
    NativeDispatch.Register flushed finished batch shut recorded failed delivered := by
  constructor
  · intro p mem
    rcases List.mem_cons.mp mem with eq | tail
    · subst p
      exact ⟨.head _, rfl⟩
    · cases List.mem_singleton.mp tail
      exact ⟨.tail _ (.head _), rfl⟩
  · cases failed <;> exact .done

noncomputable def input (sweep : SweepRecords.Stack) (calls : DeferredCalls.Stack) :
    DeferredLive.Input :=
  ⟨⟨draft, closed, some selectedRoot, work, alloc, recorded, index, raw, shut, sweep⟩,
    false, calls⟩

def delivery : Deferred → ServiceOps.State
  | .io => shut
  | _ => delivered

-- Keep the same page and caller results for every path through the
-- non-durable barrier. Only its return records change.
theorem commit (past : Filled) (ran : TransactionReplace.check = true) (r : Deferred) :
    ∃ sweep calls, let a := input sweep calls
      Invoke file changed after (a.world changed r) (delivery r) (.deferred a r) := by
  obtain ⟨sweep, checked⟩ := full
  obtain ⟨calls, log⟩ := DeferredCalls.available ⟨[], []⟩ false false batch.stored r
  have decode := (DeferredCalls.seen log).decoded
  refine ⟨sweep, calls, ⟨close past ran, fun _ => ⟨rfl, rfl⟩, checked,
    ⟨r, log⟩, ?_⟩, decode, rfl⟩
  rw [DeferredLive.Input.handoff, show (input sweep calls).stack = calls from rfl, decode]
  cases r with
  | io => rfl
  | lookup => exact registered true
  | register p => exact registered p.failed

noncomputable def logOf (a : DeferredLive.Input) (r : Deferred) : List Item :=
  [TransactionCreate.beginWrite, TransactionCreate.create, insert,
    ⟨changed, after, .deferred a r, a.world changed r, delivery r⟩]

theorem publishedRun (past : Filled) (ran : TransactionReplace.check = true) (r : Deferred) :
    ∃ sweep calls, let a := input sweep calls
      Run file TransactionCreate.opened TransactionCreate.initial (logOf a r)
        (a.world changed r) (delivery r) RangeLog.blank RangeLog.blank := by
  obtain ⟨sweep, calls, call⟩ := commit past ran r
  exact ⟨sweep, calls, .snoc past call (.quiet trivial)⟩

end TransactionFill
