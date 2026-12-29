-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GuardDrop
import Compound
import ShardsProof
import BitmapPoolClient
import AllocatorViewProof

namespace MVCC.GuardDrop.Client
open Isolation Isolation.Schedule Isolation.Schedule.Compound

def live : MemoryOps.State :=
  ⟨BitmapPool.Client.full, [], Shards.insert Shards.empty 1, .track [1], [], [], []⟩

theorem aligned : MemoryOps.Aligned cfg privateCopy.work live := by
  have ls : BitmapPool.Lists BitmapPool.Client.full [] :=
    fun _ => ⟨(fun h => by cases h), fun h => by cases h⟩
  exact ⟨rfl, Buddy.reflexive _ _, ls,
    ⟨_, (Shards.initial published.start.db.clock).add (p := 1) rfl⟩,
    ⟨.cons (fun _ h => by cases h) .nil, fun _ h => h⟩⟩

-- The transaction begins between guard construction and destruction.
-- A write to the old leaf fails the same gate at both endpoints.
theorem checked (ok : Law) :
    MemoryOps.Call cfg opened.work live released live (some 1) ∧
    MemoryOps.allowed live 0 .remove true ≠ some .edit ∧
    opened.store 1 = some (data 44) ∧ edited.store 1 = some raw ∧
    db.read edited.store snapshot.root allRows (.rows oldRows) := by
  have laws := Maps.laws dir ord
  have wait : Delayed.Interval db 1 privateCopy interval opened :=
    .read (.read .nil .begin) (.attach transaction .table (g := reg [transaction])
      rfl (.head _) True.intro rfl)
  have done := ok _ db privateCopy interval opened Post.toClose 1 live live laws
    (openingOk.verify laws init).1 rfl aligned aligned rfl wait
  exact ⟨done.2.2.2.1 raw rfl, (by intro h; cases h), removeOnDrop.2.1,
    removeOnDrop.2.2.1, removeOnDrop.2.2.2.2⟩

end MVCC.GuardDrop.Client
