-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Exit
import InstallProof

namespace MVCC.Isolation
open Reclaim
open Writers (End Rollback Cause invalidate)

variable {M : Type} {a : Api M} {x : World M} {w : Draft M} {e : End}
  {d : Disk} {j : Work}

-- Even if a failed commit has already adopted volatile system pages,
-- no irreversible cleanup may touch a durable or registered user page.
structure Abandoned (a : Api M) (x : World M) (e : End) (d : Disk) : Prop where
  inventory : Inventory a.config.size x.now d
  keep : ∀ v, Protected x.window v →
    (v.family = .data ∨ v.id = x.base.user.id ∨ invalidate e = false) →
    Image a.config.links x.disk v → Unchanged a.config.links x.disk d v

theorem unchanged (ok : Valid a x) (run : Actions a.config none x.work j)
    (e : End) : Abandoned a x e j.disk := by
  have result := run.effect ok.sound
  exact ⟨result.1.inventory,
    fun _ _ _ img => (result.2.2 _ True.intro img).2.2⟩

theorem settled (done : Abandoned a x e d) (laws : Laws a) (ok : Valid a x)
    (w : Draft M) (processed : List Nat)
    (same : Writers.evolve x.db.header w e = x.db.header) :
    Valid a (discardAfter x w e d processed) ∧
    Survivors a x (discardAfter x w e d processed) := by
  let y := discardAfter x w e d processed
  have hd : y.db.header = x.db.header := same
  have latest : y.current = x.current := congrArg MVCC.latest hd
  have base : y.base = x.base := congrArg durable hd
  have now : y.now = x.now := congrArg (fun v => v.user.id) latest
  have reg : ∀ s, Registered a x s → Protected x.window (userView s) →
      Registered a y s := by
    intro s old pin
    have stay := done.keep _ pin (.inl rfl) old.backed.image
    refine ⟨old.backed.keep laws stay, ?_, ?_⟩
    · rw [now]
      exact old.bound
    · rw [base]
      exact old.pending
  have subset : ∀ s, y.holds s → x.holds s :=
    fun _ ref => ref.elim Or.inl (fun save => .inr (Saves.holds_settle save))
  change Valid a y ∧ Survivors a x y
  refine ⟨⟨?_, ok.readers, ok.saves.settle false,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have inv : Inventory a.config.size y.now d := by rw [now]; exact done.inventory
    exact Sound.start inv _
  · rw [base, now]
    exact ok.tracked
  · rw [latest]
    exact reg _ ok.current (.inl rfl)
  · rw [base]
    exact reg _ ok.base (.inr (.inl rfl))
  · intro s ref
    have old := subset s ref
    exact reg s (ok.pins s old) (Witness.protected old ok.readers)
  · rw [base]
    exact (done.keep _ (.inr (.inl rfl)) (.inr (.inl rfl)) ok.system).1
  · intro good
    change (x.db.invalid || invalidate e) = false at good
    have flags := Bool.or_eq_false_iff.mp good
    rw [latest]
    exact (done.keep _ (.inl rfl) (.inr (.inr flags.2)) (ok.localSystem flags.1)).1
  · intro _ busy
    cases busy
  · intro s ref
    have old := subset s ref
    exact ⟨old, (done.keep _ (Witness.protected old ok.readers) (.inl rfl)
      (ok.pins s old).backed.image).2⟩

theorem interrupted (ok : Valid a x) {pass : Pass} {rows : Nat → Nat → Prop}
    {xs} (ops : Cleanup a.config (prepare x w a pass rows) x.work j xs)
    (mode : Durability) : Abandoned a x (.before mode) j.disk := by
  have result := ops.safe ok.ready ok.sound
  refine ⟨result.1.inventory, ?_⟩
  intro v pin must image
  apply result.2.2 _ _ image
  refine ⟨?_, .inl pin⟩
  cases pass with
  | normal durability =>
    cases durability with
    | deferred => exact True.intro
    | immediate =>
      cases must with
      | inl user => exact .inl user
      | inr other =>
        cases other with
        | inl base => exact .inr (Nat.le_of_eq base)
        | inr bad => cases bad
  | epilogue => exact True.intro

theorem noReturn {y : World M}
    (empty : Writers.returnedPages w e = some []) : Returned y w e :=
  ⟨[], empty, .nil, fun _ mem => by cases mem⟩

-- On a poisoned operation j can contain partial new work unrelated to
-- the last *completed* tree edit. No tree postcondition is needed on
-- this path. Only the private allocation list is authoritative.
theorem cancelled (laws : Laws a) (ok : Valid a x) (live : x.active w)
    (ops : Actions a.config none x.work j) (why : Cause) (how : Rollback) :
    Ended a x { w with allocated := j.ledger.members } (.cancel why how)
      (discard x w (.cancel why how) (rollback j how)) := by
  have good := (ops.effect ok.sound).1
  have undoAll := good.roll good.accurate.1 (fun _ h => h)
  have leaves : Abandoned a x (.cancel why how) (rollback j how) := by
    cases how with
    | clean | growthError => exact unchanged ok (ops.trans undoAll.1) _
    | ioError => exact unchanged ok ops _
  let ⟨valid, stays⟩ := settled leaves laws ok w [] rfl
  refine ⟨valid, stays, ⟨w, live, rfl, rfl, by intro h; cases h⟩,
    rfl, Writers.transition _ _ _, ?_⟩
  cases how with
  | clean | growthError =>
    exact ⟨j.ledger.members, FinishCode.drains _ _, good.accurate.1,
      fun p mem => ⟨(undoAll.2.2.2 p mem).1, (undoAll.2.2.2 p mem).2.1⟩⟩
  | ioError => exact noReturn rfl

end MVCC.Isolation
