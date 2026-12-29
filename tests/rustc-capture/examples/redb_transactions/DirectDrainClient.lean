-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DirectDrain
import NativePrepareProof

namespace MVCC.DirectDrain.Client
open Isolation Isolation.Schedule Isolation.Schedule.Post
open NativePrepare.Client

def delivered := hand done prepared.db.clock (.normal .immediate) []

theorem receipt :
    Return prepared third (.normal .immediate) b false done [] delivered ∧
    vector post.start (.normal .deferred) deferSystem false = [0] ∧
    vector post.start (.normal .deferred) deferSystem true = [] ∧
    (deferredEnd false).store 0 = none ∧ (deferredEnd true).store 0 = some raw :=
  ⟨.done, rfl, rfl, rfl, rfl⟩

-- A pending page recorded by the epilogue is a system page. The
-- second writer's ordinary deferred publication also includes the
-- new page in the pending set but leaves the post bit unset.
def pending := Unpersisted.extend Unpersisted.clear 3 true [0] []
def next : ServiceOps.State :=
  ⟨⟨bits, [], Shards.insert Shards.empty 2, .closed, [], [], []⟩, pending⟩
def issued := hand next 4 (.normal .deferred) []
def released := issued.returned (stage (deferredEnd false).window .deferred)
  0 free [Pages.page 0]

theorem replies :
    Return post.start editor (.normal .deferred) deferSystem false next [] released ∧
    Return post.start editor (.normal .deferred) deferSystem true next [] issued ∧
    issued.pending.pages 0 = true ∧ issued.pending.post 0 = true ∧
    issued.pending.pages 2 = true ∧ issued.pending.post 2 = false ∧
    released.pending.pages 0 = false ∧ released.pending.post 0 = false ∧
    released.pending.pages 2 = true := by
  have ls : BitmapPool.Lists bits [] :=
    fun _ => ⟨(fun h => by cases h), fun h => by cases h⟩
  exact ⟨.step (bits := free) (free := [Pages.page 0])
    ⟨.next .nil .give, ls.clear _, .cons (fun _ h => by cases h) .nil⟩ .done,
    .done, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end MVCC.DirectDrain.Client
