-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderEventsClient
import QueryCallsProof
import GuardOpsProof

namespace MVCC.ReaderEvents
open Isolation GuardOps PublicMap QueryCalls

theorem resolved (calls : QueryCalls.Law) {f : File} {s : Store} {r : Root}
    (found : Opened f s r) : (api f).present s r := by
  obtain ⟨table, hit⟩ := found
  rw [Api.present, (calls f s r).1 _ hit]
  rfl

theorem admitKind (calls : QueryCalls.Law) {f : File} {s : Store} {r : Root} {k : Kind}
    (found : Allowed f s r k) : (api f).admits s r k := by
  cases k
  · exact found
  · exact resolved calls found
  all_goals exact found

theorem reading (calls : QueryCalls.Law) {f : File} {x : State} (ok : Valid (api f) x)
    {op : Access} {y : State} (event : Invoke f x op y) : Reading (api f) x op y := by
  cases event with
  | start a => exact ((GuardOps.law f x ok).1 a).2.1
  | reject => exact .reject
  | attach h k atI live kind opened => exact .attach h k atI live kind (admitKind calls opened)
  | owned h a atI live kind seen => exact .owned h a atI live kind ((calls f _ _).2.2.2 a seen)
  | drop h atI live => exact .drop h atI live
  | answer q v has use seen => exact .answer q v has use ((calls f _ _).2.2.1 q v seen)

theorem law (tables : OrderedTrees.Law) : Law := by
  intro f x ok
  have calls := QueryCalls.law tables
  have guards := GuardOps.law f x ok
  refine ⟨fun a => ⟨(guards.1 a).1, .start a⟩, ?_, fun _ _ => resolved calls⟩
  intro op y event
  have step := reading calls ok event
  exact ⟨step, guards.2.1 op y step⟩

end MVCC.ReaderEvents
