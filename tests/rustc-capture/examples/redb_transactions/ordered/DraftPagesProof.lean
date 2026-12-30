-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DraftChange
import DraftClose

namespace MVCC.DraftPages
open Reclaim Isolation PublicMap
open GuardOps (State)

variable {f : File} {x y : State} {s t : ServiceOps.State}
  {i : Driver.Input Rows}

theorem read (paths : Tracked f x) {a : Access} (op : Reading (api f) x a y) :
    Tracked f y := by
  cases op <;> exact paths

theorem idle (valid : Valid (api f) x) {e w}
    (done : Step (api f) x (.finish w e) y) : Tracked f y := by
  cases done with
  | finish exit =>
    have db := (exit.ended (PublicMap.laws f) valid).2.2.2.1
    intro v active
    rw [World.active, db] at active
    cases active

theorem one (driver : PublicDriver.Law) (events : TableEvents.Law) (moves : MoveTable.Law)
    (ready : PublicDriver.Ready f x s) (paths : Tracked f x)
    (op : PublicDriver.Invoke f x s i y t) : Tracked f y := by
  have invoke := (((driver f).2 _ _ ready).1 _ _ _ op).1
  have step := (invoke.refine (PublicMap.laws f) ready.valid ready.service).1.step
  cases op with
  | read =>
    cases step with
    | read access => exact read paths access
  | start =>
    intro w active
    have eq : Writers.start x.db = w := Option.some.inj active
    subst w
    exact initial f x.start.work x.current.user.root
  | failedStart issued free =>
    intro w active
    have prior : x.db.writer = some w := by cases issued <;> exact active
    cases free.1.symm.trans prior
  | inspect | openTable | save | drop | delete | forget | paginate => exact paths
  | system root active ops => exact system ready paths active root ops
  | change active edit => exact change events moves ready paths active edit
  | @restore w j _ _ _ _ p root _ _ _ _ _ =>
    intro v active
    have eq : Writers.advance w (restored p root j) = v := Option.some.inj active
    subst v
    exact initial f j p.snap.root
  | commit | cancel => exact idle ready.valid step

theorem prefixReady (driver : PublicDriver.Law) (events : TableEvents.Law)
    (moves : MoveTable.Law) {pool bits xs c d} (start : Start f pool bits)
    (path : PublicDriver.Run f (World.empty [] pool) (PhysicalDriver.initial bits pool)
      xs x s d c) : PublicDriver.Ready f x s ∧ Tracked f x := by
  induction path with
  | nil => exact ⟨(driver f).1 _ _ start, fun _ active => by cases active⟩
  | snoc _ op _ ih =>
    have next := ((driver f).2 _ _ ih.1).1 _ _ _ op
    exact ⟨next.2.2, one driver events moves ih.1 ih.2 op⟩

theorem law (driver : PublicDriver.Law) (events : TableEvents.Law) (moves : MoveTable.Law) :
    Law := by
  intro f
  refine ⟨fun _ _ _ _ _ _ start path => (prefixReady driver events moves start path).2, ?_⟩
  intro x s ready paths
  exact ⟨fun _ _ _ => one driver events moves ready paths,
    fun _ _ _ _ _ _ => closed events ready paths⟩

end MVCC.DraftPages
