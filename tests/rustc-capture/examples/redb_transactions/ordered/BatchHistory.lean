-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Materialize
import DurableExample

namespace MVCC.BatchHistory
open Reclaim Isolation PublicMap LiveDriver
open GuardOps (State)
open RangeLog (blank)

-- Start at writer close, with one reader of version zero. After a
-- successful deferred publication, the next writer persists the
-- map under two keys. Both its sweeps leave this page allocated.
def Law :=
  ∃ (f : File) (x : State) (s : ServiceOps.State) (y : State) (t u : ServiceOps.State)
      (a : DeferredLive.Input) (b : DurableLive.Input) (z : State) (v : ServiceOps.State),
    let sweep := b.flush.sweep
    let w := y.start
    let j := Materialize.numbered w sweep.data
    let path := DurableExample.Case.done.path
    let xs : List Item := [
      ⟨x, s, .deferred a (.register .done), y, t⟩,
      ⟨y, t, .service .start, w, u⟩,
      ⟨w, u, .service .admin, j, u⟩,
      ⟨j, u, .durable b [] path, z, v⟩]
    Ready f x s ∧ s.alloc.deferred = 400 :: List.range 400 ∧
    Run f x s xs z v blank blank ∧ Replay f x s xs z v blank blank ∧
    y.now = 1 ∧ z.now = 2 ∧ z.window.durable = 2 ∧ z.db.invalid = false ∧
    GuardOps.references x 0 = some 1 ∧ GuardOps.references z 0 = some 1 ∧
    sweep.source.memory = [(1, s.alloc.deferred)] ∧
    sweep.data = [⟨⟨1, 0⟩, List.range 400⟩, ⟨⟨1, 1⟩, [400]⟩] ∧
    QueueIndex.expected w .immediate .data 400 = some ⟨1, 0⟩ ∧
    ¬QueueIndex.Matches w .immediate .data sweep.data ∧
    QueueIndex.Published z sweep.source.data sweep.data ∧
    QueueIndex.retired z.disk .data 400 = some ⟨1, 1⟩ ∧ Live z.store 400

end MVCC.BatchHistory
