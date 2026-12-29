-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PlanRead
import ForwardLaunch

namespace Update.Plan
open Spec Dispatch TreeFlow TreeEdit PageLog Machine

variable {fixed : Bool} {c : Config} {cmp : Compare} {b : Direct.Instance}

theorem straight {q : Schedule} {events}
    (noWrites : q.requests = []) (calls : q.Straight events []) :
    q = ⟨events, [], [], none, [], []⟩ := by
  obtain ⟨es, ds, log, effect⟩ := calls
  obtain ⟨sub, top⟩ := List.append_eq_nil_iff.mp noWrites
  exact Schedule.eq_of_fields es ds log effect sub top

theorem empty (law : RemoveEmpty fixed c b (Output fixed c cmp)) :
    Empty fixed c cmp b := by
  intro σ τ a k valid typed ok
  obtain ⟨q, none, calls, launch⟩ := law τ a.db a.before k typed
  cases straight none calls
  have ran := Trial.executed (a := a) (w := idle) valid rfl launch ok
  apply ran.map
  intro out observed
  obtain ⟨⟨held, saved, head, map⟩, read⟩ := observed
  exact ⟨held, Trial.seen read saved head rfl (read.2.2.1 saved), map⟩

theorem create (law : Machine.Create fixed c b (Output fixed c cmp)) :
    Create fixed c cmp b := by
  intro σ τ a d p buf k v valid contract track input size space ok
  obtain ⟨q, sub, top, ⟨es, ds, log, effect⟩, launch⟩ :=
    law τ a.db a.before d contract track p buf k v input size space
  have same : q = (spawn c p buf k v).q :=
    Schedule.eq_of_fields es ds log effect sub top
  subst q
  have ran := Trial.executed (a := a) (w := spawn c p buf k v) valid rfl launch ok
  apply ran.map
  intro out observed
  obtain ⟨⟨saved, head, map⟩, read⟩ := observed
  exact ⟨Trial.seen read saved head rfl (read.2.2.1 saved), map⟩

end Update.Plan
