-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ShardFrames
import ShardsProof

namespace MVCC.ShardFrames.Client
open Shards TypedCalls MirEvidenceOwnershipMir

-- The very same page number takes the slow path after a removal,
-- while its exact membership and the result of contains are false.
def stale := (remove (insert empty 0) 0).2

theorem staleBit (law : Law) :
    marked stale 0 = true ∧ contains stale 0 = false ∧
    ∃ t, Uses body_contains [0] t ∧ ReaderFrames.Completed t (probe stale 0) false false ∧
      ¬Uses body_contains (lookup empty 0) t := by
  have result := (law stale 0).1
  obtain ⟨t, h⟩ := result.1
  have bit : marked stale 0 = true := by
    change BitmapOps.atBit (flag empty.filter (hash 0)) (hash 0) = true
    rw [Shards.bit, ite_eq_left rfl]
  have slow : lookup stale 0 = [0] := by rw [lookup, miss, bit]; rfl
  have absent : contains stale 0 = false := by
    change (if marked stale 0 then has stale 0 else false) = false
    rw [bit, ite_eq_left rfl]
    change ((if shard 0 = shard 0 then ([0] : List Nat).filter (fun q => q != 0)
      else [0]).contains 0) = false
    rw [ite_eq_left rfl]
    rfl
  rw [slow] at h
  rw [slow, absent] at result
  refine ⟨bit, absent, t, h, result.2 _ h, ?_⟩
  intro fresh
  have bad : [0] = [1] := h.2.symm.trans fresh.2
  cases bad

theorem duplicate (p : Nat) :
    record p (insert empty p)
      (.call 12 "alloc::collections::BTreeSet::<T, A>::insert" [.result 11, .input 2]) = none := by
  have yes : has (insert empty p) p = true := by
    apply List.contains_iff_mem.mpr
    change p ∈ (if shard p = shard p then p :: empty.rows (shard p) else empty.rows (shard p))
    rw [ite_eq_left rfl]
    exact .head _
  rw [record, yes, ite_eq_left rfl]

end MVCC.ShardFrames.Client
