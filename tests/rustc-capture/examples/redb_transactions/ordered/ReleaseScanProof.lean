-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReleaseScanClient
import PostCallsProof

namespace MVCC.ReleaseScan
open Reclaim Isolation ServiceOps

variable {M : Type} {a : Api M} {x y : World M} {s t : State} {purge : Nat}
  {ps : List Nat} {sweep : Outcome.Sweep}

theorem erase (calls : Service a x s purge ps sweep y t) :
    NativePost.RunPost a x s purge sweep y t := by
  cases calls with
  | interrupted n table read ops => exact .interrupted n table read ops
  | scanned table read next => exact .scanned table read next

theorem pages (calls : Service a x s purge ps sweep y t) :
    PostCalls.pages ps sweep = ps := by
  cases calls with
  | interrupted => rfl
  | scanned => cases ps <;> rfl

theorem observed (calls : Service a x s purge ps sweep y t)
    {stack} (seen : PostCalls.Seen ps sweep stack) : releases stack = ps := by
  have same := pages calls
  cases stack with
  | some s => exact seen.2.1.trans same
  | none =>
    have absent : sweep = .off := seen.2
    rw [absent] at same
    exact same

theorem law : Law := by
  intro M a x s purge sweep y t
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro op
    cases op with
    | interrupted n table read ops => exact ⟨_, .interrupted n table read ops⟩
    | scanned table read next => exact ⟨_, .scanned table read next⟩
  · intro op
    obtain ⟨_, calls⟩ := op
    exact erase calls
  · intro ps op
    refine ⟨PostCalls.available ps sweep, ?_⟩
    intro stack raw
    have seen := PostCalls.seen raw
    exact ⟨observed op seen, seen⟩

end MVCC.ReleaseScan
