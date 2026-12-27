-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RollbackProof

namespace MVCC.Isolation
open Reclaim
open Writers (End finish start)

variable {M : Type} {a : Api M} {x y z : World M} {w : Draft M}
  {e : End} {b second : Flush} {failed : Bool}

theorem interruptedDb (eq : y.db = finish x.db w (.installed .immediate false))
    (d : Disk) :
    (discard y (start y.db) (.before .deferred) d).db =
      finish x.db w (.installed .immediate true) := by
  change finish y.db (start y.db) (.before .deferred) = _
  rw [eq]
  simp only [finish, Writers.evolve, Writers.invalidate, Writers.mustRepair,
    Bool.or_true, Bool.or_false]

-- The second private epoch has no new customer-visible write handle.
-- Its input user map is the result of the first publication. Use the
-- exact clock returned by the first step, even after earlier aborts.
theorem extraId (live : Writing a x w)
    (first : Installed a x w (.normal .immediate) b false y) :
    fresh y.db = w.version.user.id + 1 := by
  have clock : y.db.clock = w.version.user.id := by
    rw [first.2.2.1]
    exact live.issued.2.1.symm
  change max y.db.clock y.now + 1 = _
  rw [clock, World.now, first.2.2.2.1]
  exact congrArg Nat.succ (Nat.max_self _)

theorem extraDb (live : Writing a x w)
    (first : Installed a x w (.normal .immediate) b false y)
    (last : z.db = finish y.start.db (second.close (start y.db))
      (.installed .deferred failed)) :
    z.db = finish x.db (b.close w) (.epilogue second.system failed) := by
  have user : (second.close (start y.db)).version =
      Writers.extra (b.close w).version second.system := by
    change Version.mk ⟨fresh y.db, y.current.user.root, y.current.user.data⟩ _ = _
    rw [extraId live first, first.2.2.2.1]
    rfl
  rw [last]
  simp only [finish, World.start, Writers.openWriter, Writers.evolve,
    Writers.invalidate, Writers.mustRepair, user, extraId live first]
  rw [first.2.2.1]
  simp only [finish, Writers.evolve, Writers.invalidate, Writers.mustRepair,
    Bool.or_false]
  rfl

theorem DataFlush.stable {directory finalized j}
    (flush : DataFlush a x w directory finalized j) (laws : Laws a)
    (ok : Valid a x) : Stable a x (x.flushed w directory j) := by
  apply ok.edit laws flush.live (c := change .relocate directory
    w.version.user.data w.version.system j none) flush.ops rfl
  refine ⟨(fun h => by cases h), ?_⟩
  change a.tableTree _ ((a.resolve _ directory).getD none) _
  rw [flush.found]
  exact flush.tree

theorem Flushed.connect (h : Flushed a x w y) (laws : Laws a)
    (b : Flush) (e : End) :
    Connected a x w (b.close w) e y := by
  refine ⟨rfl, rfl, fun _ => ?_⟩
  rw [h.1]
  exact (laws.stable _ _ _ h.2).symm

theorem Exit.ended (step : Exit a x w e y) (laws : Laws a) (ok : Valid a x) :
    Ended a x w e y := by
  induction step with
  | @flush x draft directory finalized j w e y data _ next ih =>
    have stable := data.stable laws ok
    let ⟨valid, kept, ⟨middle, active, id, contents, linked⟩, db, _, returned⟩ :=
      ih stable.1
    have equal : Writers.finishData draft directory j.ledger.members = middle :=
      Option.some.inj active
    subst middle
    have stays : Survivors a x (x.flushed draft directory j) :=
      fun s ref => ⟨ref, stable.2.1 s ref⟩
    refine ⟨valid, Survivors.trans ok stays kept, ⟨_, data.live, id, contents, ?_⟩,
      db, Writers.transition _ _ _, returned⟩
    intro success
    have same : a.resolve j.disk.arena.store directory =
        a.resolve y.store w.version.user.root := linked success
    rw [← same, data.found]
    exact data.same
  | @early x w j mode live _ _ ops =>
    let ⟨valid, stays⟩ := settled (unchanged ok ops (.before mode)) laws ok w [] rfl
    exact ⟨valid, stays, ⟨_, live, rfl, rfl, by intro h; cases h⟩,
      rfl, Writers.transition _ _ _, noReturn rfl⟩
  | cancel why how active _ ops => exact cancelled laws ok active ops why how
  | @storage x w j live ops =>
    let ⟨valid, stays⟩ := settled (unchanged ok ops .storageDrop) laws ok w [] rfl
    exact ⟨valid, stays, ⟨_, live, rfl, rfl, by intro h; cases h⟩,
      rfl, Writers.transition _ _ _, noReturn rfl⟩
  | @before x w j _ mode rows live _ closed ops processed =>
    let ⟨valid, stays⟩ := settled (Isolation.interrupted ok ops mode)
      laws ok w processed rfl
    exact ⟨valid, stays, ⟨_, live, rfl, rfl, by intro h; cases h⟩,
      rfl, Writers.transition _ _ _, noReturn rfl⟩
  | @refused x w mode b live _ ready =>
    let ⟨valid, stays⟩ := settled (Isolation.interrupted ok ready.ops mode)
      laws ok (b.close w) b.processed rfl
    exact ⟨valid, stays, ⟨_, live, rfl, rfl, by intro h; cases h⟩,
      rfl, Writers.transition _ _ _, noReturn rfl⟩
  | installed mode b failed live allowed first =>
    have installed := first.installed laws ok live
    exact ⟨installed.1, installed.2.1, ⟨_, live, installed.flushed.connect laws b _⟩,
      installed.2.2.1, Writers.transition _ _ _, noReturn rfl⟩
  | @interrupted x w y j _ b rows active first ops =>
    have early := first.installed laws ok active
    have stop := Isolation.interrupted early.1 ops .deferred
    let ⟨done, still⟩ := settled stop laws early.1 (start y.db) [] rfl
    have frame : Frame a.config.links (seed y.current.user.root)
        y.store j.disk.arena.store :=
      (stop.keep _ (.inl rfl) (.inl rfl) early.1.current.backed.image).2.1
    rw [early.2.2.2.1] at frame
    have flushed : Flushed a x w
        (discard y (start y.db) (.before .deferred) j.disk) :=
      ⟨early.flushed.1, early.flushed.2.trans frame⟩
    exact ⟨done, Survivors.trans ok early.2.1 still,
      ⟨_, active, flushed.connect laws b _⟩, interruptedDb early.2.2.1 _,
      Writers.transition _ _ _, noReturn rfl⟩
  | @epilogue x w y z b next failed active first room last =>
    have early := first.installed laws ok active
    have free : Writers.continuable y.db := by
      refine ⟨?_, ?_, room⟩
      · rw [early.2.2.1]; rfl
      · rw [early.2.2.1]
        have valid := (ok.writer w active).issued.2.2.2.2
        change (x.db.invalid || false) = false
        rw [valid]
        rfl
    have middle := (early.1.continueWriter free).1.1
    have late := last.installed laws middle rfl
    have stays : Survivors a y _ := late.2.1
    have frame : Frame a.config.links (seed y.current.user.root) y.store z.store :=
      late.flushed.2
    rw [early.2.2.2.1] at frame
    have flushed : Flushed a x w z := ⟨early.flushed.1, early.flushed.2.trans frame⟩
    exact ⟨late.1, Survivors.trans ok early.2.1 stays,
      ⟨_, active, flushed.connect laws b _⟩, extraDb (ok.writer w active) early late.2.2.1,
      Writers.transition _ _ _, noReturn rfl⟩

theorem exitLaw : ExitLaw :=
  fun _ _ _ _ _ _ laws ok step => step.ended laws ok

end MVCC.Isolation
