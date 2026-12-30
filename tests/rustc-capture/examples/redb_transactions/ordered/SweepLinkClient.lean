-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SweepLink
import SweepDeviceProof
import SweepExample

namespace MVCC.SweepLink
open Reclaim Isolation Driver Driver.Loops SweepImage

variable {M R T C W A : Type} {x : World M} {m : Durability}
variable {a : Tables} {s : ServiceOps.State} {i : Calls T C W A}
variable {d u : Batch} {f : Site} {r : Input R} {out h p}

theorem valid (x : World M) (d u : Batch) (f : Site) (m : Durability) :
    DeviceCall.Valid (request x d u f m) := by
  cases m with
  | immediate => exact SweepDevice.law.1 _ _ _ _
  | deferred => exact SweepDevice.law.2 _ _ _ _ _

theorem submitted {xs} {is : List (WorkImage.Call T)}
    (start : WorkImage.Entered xs is) :
    is.map (fun j => (j.view.read j.input.after).log.removed.reverse) = xs := by
  induction xs generalizing is with
  | nil => cases is <;> first | rfl | cases start
  | cons v xs ih =>
    cases is with
    | nil => cases start
    | cons j rest =>
      have seen := DeviceCall.Client.outcome (HorizonDevice.law.mark v) start.1
      rw [List.map_cons, seen.1, List.reverse_reverse, ih start.2]

def decoded (s : SweepDevice.State) : Option Family :=
  match s.locals 0 with
  | .returned true => if s.log.system.isSome then some .system else some .data
  | _ => none

theorem reply (site : Site.Valid m d u f)
    (done : DeviceCall.Started (request x d u f m) r) :
    (output r).locals 0 = .returned (failure f).isSome ∧
    (output r).log.system = system x m f ∧
    (output r).log.marks.reverse = WorkImage.batches m (d.ids ++ u.ids) (stop m d f) ∧
    decoded (output r) = failure f := by
  have result := DeviceCall.Client.outcome (valid _ _ _ _ _) done
  cases m <;> cases f
  all_goals try (have impossible : Durability.deferred = .immediate := site.1; cases impossible)
  all_goals
    (refine ⟨result.1, result.2.2.1, result.2.2.2.1, ?_⟩
     have ret : (output r).locals 0 = _ := result.1
     have admin : (output r).log.system = _ := result.2.2.1
     unfold decoded
     rw [ret, admin]
     rfl)

theorem forwarded (seen : SweepImage.Applied x m s (stop m d f) a i d u out h p)
    (start : DeviceCall.Started (request x d u f m) r) :
    Forwarded i d (output r) m := by
  have call := seen.data
  cases m with
  | immediate =>
    cases eq : i.process <;> rw [eq] at call
    · exact eq
    · cases call
  | deferred =>
    cases eq : i.process <;> rw [eq] at call
    · cases call
    case some j =>
      cases p with
      | none => cases call
      | some t =>
        have done := call.worker.result.2
        have table := (SweepRecords.planned x .deferred
          (a.stack h (some t))).symm.trans seen.trace.schedule
        rw [SweepRecords.batches, SweepRecords.entries, Option.bind_some] at table
        obtain ⟨_, _, pair⟩ := Option.map_eq_some_iff.mp table
        have batch := congrArg Prod.fst pair
        refine ⟨j, eq, ?_⟩
        dsimp only
        rw [done]
        have marker := (DeviceCall.Client.outcome (valid _ _ _ _ _) start).2.1
        refine ⟨?_, marker⟩
        simp only [ProcessDevice.finish, ProcessDevice.enter, ProcessDevice.start,
          List.append_nil, List.reverse_reverse]
        exact congrArg Batch.ids batch.symm

end MVCC.SweepLink
