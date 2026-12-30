-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TrimExampleClient
import TrimLiveProof
import DurableExampleProof

namespace MVCC.TrimExample
open Reclaim Isolation PublicMap SnapshotSchedule Pages FileSpace
open GuardOps (State)
open PhysicalDriver.Client (bits pool vacant lists)
open BitmapPool.Client (pair reserved)

def grid := BitmapOps.put reserved (page 0) false
def cut := shut.resized grid [page 0]
def batchInput (sweep : SweepRecords.Stack) :=
  { DurableExample.input sweep with closed := cut }

theorem allocated : TrimCut.Ready batch.finalWork.disk shut full := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩, ?_, ?_, lists, ?_⟩
  · rintro _ ⟨_, h⟩
    cases h
  · intro p mem
    change p ∈ [pair] at mem
    cases List.eq_of_mem_singleton mem
    exact ⟨by decide, .inr ⟨rfl, by decide⟩⟩
  · exact ⟨.cons (fun _ h => by cases h) .nil, fun _ _ _ ⟨_, hit⟩ => by cases hit⟩

theorem changes : TrimRun.Run true shut full cut kept turn := by
  have left : BitmapPool.Lists reserved [] :=
    TrimRun.Client.mark (p := pair) lists (by intro hit; cases hit)
  have move : TrimCut.Resize shut full (TrimCut.reduction true shut full) grid [page 0] :=
    ⟨.more (p := page 1) rfl (.split rfl (.mark rfl)) .endAt,
      left.clear _, .cons (fun _ h => by cases h) .nil⟩
  exact .more (Nat.succ_ne_zero 0) move (.stop rfl)

theorem old : unused shut.alloc.free 0 1 :=
  ⟨pair, .head _, rfl, Nat.zero_le _, Nat.lt_succ_self _⟩

theorem available : unused cut.alloc.free 0 0 :=
  ⟨page 0, .head _, rfl, Nat.zero_le _, Nat.lt_succ_self _⟩

theorem withdrawn : ¬unused cut.alloc.free 0 1 := by
  rintro ⟨p, mem, _, _, last⟩
  change p ∈ [page 0] at mem
  cases List.eq_of_mem_singleton mem
  exact Nat.lt_irrefl 1 last

def finalState (fail : Bool) : State :=
  if fail then DurableExample.before else DurableExample.primary

def endState (fail : Bool) :=
  if fail then cut else DirectDrain.hand cut 1 (.normal .immediate) []

theorem work (sweep : SweepRecords.Stack) (stack : DurableCalls.Stack)
    (call : TypedCalls.Call) (fail : Bool) :
    DurableLive.Service file active ⟨batchInput sweep, stack⟩ [] (attempt call fail).route
      (finalState fail) (endState fail) := by
  cases fail with
  | true => exact .disk _
  | false =>
    exact .write (mid := endState false) _ .done
      (show fits (fresh DurableExample.primary.db) from by unfold fits; decide)
      (.scanned (ids := []) (job := .flush) DurableExample.table rfl (.idle _ _))

end MVCC.TrimExample
