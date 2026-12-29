-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublishTrailSpec
import FrameRun
import Init.Data.List.Lemmas

namespace Update.Publish.Trail
open Spec Dispatch TreeFlow TreeFlow.Repair TreeFlow.RemovePath PageLog
open PlanDelete Direct.Repair

private theorem inject {x y} (h : success x = success y) : x = y := by
  cases h
  rfl

private theorem one {c x y} (first : Frame.Executes c (success x))
    (second : Frame.Executes c (success y)) : x = y := by
  obtain ⟨_, a, u⟩ := first
  obtain ⟨_, b, v⟩ := second
  exact inject (Frame.unique u v (a.trans b.symm))

theorem unique {b w input plan t u x y}
    (first : Executes b w input plan t x) (second : Executes b w input plan u y) :
    t = u ∧ x = y := by
  obtain ⟨s, a, m, h⟩ := first
  obtain ⟨s', a', m', h'⟩ := second
  have ret := one a a'
  have body := m.trans ((congrArg plan.resume ret).trans m'.symm)
  have same : t = u := by
    cases t
    cases u
    cases s.trans s'.symm
    cases ret
    cases body
    rfl
  subst u
  exact ⟨rfl, one h h'⟩

private theorem execute {c : Frame.Code} {v}
    (path : c.start.serves c.body v) : Frame.Executes c v := by
  obtain ⟨_, eq, all⟩ := path
  exact ⟨_, eq, (all _).mpr rfl⟩

def Returned (plan : Plan) (x : Data) : Record :=
  ⟨plan.sub.start.inputs, x, plan.resume x⟩

variable {b : Bool} {w : Parent} {input x : Data} {u : Reply}

private theorem fromStart {next rest}
    (path : Started b w input next)
    (done : ∀ i s, next i s → Frame.Determines (repair b) i s rest x) :
    Frame.Determines (repair b) 0 (init (w.source input)) (start b w ++ rest) x := by
  unfold start
  rw [List.append_assoc, List.cons_append]
  exact Frame.forward path fun _ _ h => Frame.primitive .tracker h fun _ _ h =>
    Frame.forward h done

theorem redirectRun {r : Redirect} {own} (path : Updated b r own) :
    let plan := replace b r own
    Executes b ⟨r.a, r.i⟩ (subtree r.child) plan (Returned plan (r.answer own))
      (subtree (r.returned own)) := by
  obtain ⟨helper, body⟩ := path
  refine ⟨rfl, execute ?_, rfl, execute ?_⟩
  · dsimp only [replace, Frame.Start.serves]
    unfold Replace at helper
    split at helper
    · rename_i h
      rw [ite_eq_left h]
      exact Frame.run helper
    · rename_i h
      rw [ite_eq_right h]
      split at helper
      · rename_i ho
        rw [ite_eq_left ho]
        exact Frame.run helper
      · rename_i ho
        rw [ite_eq_right ho]
        exact Frame.forward helper fun _ _ h => Frame.primitive .tracker h fun _ _ ret =>
          Frame.run ret
  · dsimp only [Frame.Start.serves, Returned, replace, Main.inputs,
      List.nil_append, Frame.events]
    rw [← List.map_append]
    exact Frame.run body

theorem pruneRun {last} (path : Dropped b w u)
    (sub : Frame.Executes (ending b w.c w.without last) (success u.arg)) :
    let plan := prune b w last
    Executes b w gone plan (Returned plan u.arg) u.arg := by
  refine ⟨rfl, sub, rfl, execute ?_⟩
  dsimp only [Frame.Start.serves, Returned, prune, Main.inputs, List.nil_append]
  apply fromStart path.2
  intro i s run
  simp only [List.cons_append, List.append_assoc, List.nil_append]
  exact Frame.run run

theorem spareRun {l : Leaves} {last} (path : Spared b l u)
    (sub : Frame.Executes (ending b l.c l.exchanged last) (success u.arg)) :
    let plan := spare b l last
    Executes b l.p l.m.job.input plan (Returned plan u.arg) u.arg := by
  refine ⟨rfl, sub, rfl, execute ?_⟩
  dsimp only [Frame.Start.serves, Returned, spare, Main.inputs]
  rw [List.append_assoc, List.append_assoc, List.append_assoc,
    List.singleton_append]
  apply fromStart path.2
  intro i s run
  apply Frame.forward run
  intro i s next
  apply Frame.primitive .tracker next
  intro i s done
  simpa only [exchange, List.append_assoc, List.cons_append, List.nil_append,
    Frame.events] using Frame.run done

theorem sweepRun {m : Merge} {header pushes need z last}
    (path : Sweep b m u.arg header (pushes ++ deliver b m need z))
    (sub : Frame.Executes (ending b m.p.c (m.p.rebuilt z) last) (success u.arg)) :
    let plan := sweep b m header pushes need z last
    Executes b m.p m.job.input plan (Returned plan u.arg) u.arg := by
  refine ⟨rfl, sub, rfl, execute ?_⟩
  dsimp only [Frame.Start.serves, Returned, sweep, Main.inputs]
  rw [List.append_assoc, List.append_assoc, List.append_assoc,
    List.singleton_append]
  apply fromStart path
  intro i s run
  apply Frame.forward run
  intro i s next
  apply Frame.primitive .tracker next
  intro i s done
  simpa only [List.append_assoc, Frame.events] using Frame.run done

end Update.Publish.Trail
