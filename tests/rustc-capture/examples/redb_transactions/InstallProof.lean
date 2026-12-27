-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FlushProof
import DeferredQueueProof

namespace MVCC.Isolation
open Reclaim

variable {M : Type} {a : Api M} {x y z : World M} {w : Draft M}
  {pass : Pass} {b : Flush} {failed : Bool} {s : Snapshot M}

theorem Survivors.trans (ok : Valid a x) (one : Survivors a x y)
    (two : Survivors a y z) : Survivors a x z := by
  intro v ref
  let ⟨mid, second⟩ := two v ref
  let ⟨first, stay⟩ := one v mid
  exact ⟨first, (stay.1.trans second.1).preserves
    ((ok.pins v first).backed.image.covered ok.sound.inventory)⟩

theorem installedCurrent (x : World M) (w : Draft M) (pass : Pass) (b : Flush)
    (failed : Bool) :
    (install x w pass b failed).current = (b.close w).version :=
  (MVCC.Publication.visible M x.db.header (b.close w).version pass.mode).1

theorem installedBase (x : World M) (w : Draft M) (pass : Pass) (b : Flush)
    (failed : Bool) :
    (install x w pass b failed).base =
      match pass.mode with
      | .immediate => (b.close w).version
      | .deferred => x.base := by
  change durable (publish x.db.header (b.close w).version pass.mode) = _
  have base := (MVCC.Publication.visible M x.db.header
    (b.close w).version pass.mode).2.2.2.2
  cases mode : pass.mode <;> rw [mode] at base <;> exact base.2.2

theorem installedSaves (x : World M) (w : Draft M) (pass : Pass) (b : Flush)
    (failed : Bool) :
    (install x w pass b failed).tracker.saves =
      x.tracker.saves.settle (pass.settle failed) := by
  change ((x.tracker.finish (pass.settle failed)).publish _ pass.mode _ _).saves = _
  cases pass.mode <;> rfl

theorem installedPending (x : World M) (w : Draft M) (b : Flush)
    (failed : Bool) (mode : pass.mode = .deferred) :
    (install x w pass b failed).tracker.pending = x.db.clock :: x.tracker.pending := by
  change ((x.tracker.finish (pass.settle failed)).publish _ pass.mode _ _).pending = _
  rw [mode]
  rfl

theorem afterStamp (live : Writing a x w) (pass : Pass) (b : Flush)
    (failed : Bool) : (install x w pass b failed).now = x.db.clock := by
  rw [World.now, installedCurrent]
  exact live.issued.2.1

-- Each new deferred id enters pending. All older deferred ids stay
-- there, including those skipped as work hints. On a durable commit
-- the new durable id dominates every old reference instead.
theorem carried (h : Prepared a x w pass b) (ok : Valid a x) (laws : Laws a)
    (live : Writing a x w) (failed : Bool) (pin : Protected x.window (userView s))
    (old : Registered a x s) :
    Registered a (install x w pass b failed) s ∧
      Preserves a.config.links (seed s.root) x.store
        (install x w pass b failed).store := by
  let ⟨kept, same⟩ := h.keep laws ok live failed pin old
  have newer := Nat.lt_of_le_of_lt old.bound live.issued.2.2.1
  refine ⟨⟨kept, ?_, ?_⟩, same⟩
  · rw [afterStamp live]
    exact Nat.le_of_lt newer
  · rw [installedBase]
    cases mode : pass.mode with
    | immediate =>
      intro impossible
      have ge : s.id ≤ w.version.user.id := by
        rw [live.issued.2.1]
        exact Nat.le_of_lt newer
      exact False.elim (Nat.not_lt_of_ge ge impossible)
    | deferred =>
      intro gt
      rw [installedPending x w b failed mode]
      exact .tail _ (old.pending gt)

theorem newStamp (h : Prepared a x w pass b) (ok : Valid a x) (laws : Laws a)
    (live : Writing a x w) (failed : Bool) :
    Registered a (install x w pass b failed) w.version.user := by
  refine ⟨h.latest laws ok live failed, ?_, ?_⟩
  · rw [afterStamp live, live.issued.2.1]
    exact Nat.le_refl _
  · rw [installedBase]
    cases mode : pass.mode with
    | immediate => exact fun lt => False.elim (Nat.lt_irrefl _ lt)
    | deferred =>
      intro _
      rw [installedPending x w b failed mode, live.issued.2.1]
      exact .head _

theorem pins (h : Prepared a x w pass b) (ok : Valid a x) (laws : Laws a)
    (live : Writing a x w) (failed : Bool)
    (ref : (install x w pass b failed).holds s) :
    Registered a (install x w pass b failed) s ∧ x.holds s ∧
      Preserves a.config.links (seed s.root) x.store
        (install x w pass b failed).store := by
  have before : x.holds s := by
    cases ref with
    | inl r => exact .inl r
    | inr save =>
      rw [installedSaves] at save
      exact .inr (Saves.holds_settle save)
  let ⟨after, kept⟩ :=
    carried h ok laws live failed (Witness.protected before ok.readers) (ok.pins _ before)
  exact ⟨after, before, kept⟩

theorem Prepared.installed (h : Prepared a x w pass b) (ok : Valid a x)
    (laws : Laws a) (live : Writing a x w) (failed : Bool) :
    Installed a x w pass b failed (install x w pass b failed) := by
  let y := install x w pass b failed
  have fresh := newStamp h ok laws live failed
  have issue := h.issuable ok live
  have inv := (h.cleaned ok).1.inventory
  have sys : Image a.config.links y.disk (systemView (b.close w).version) :=
    issue.current inv h.system
  have base := installedBase x w pass b failed
  have current := installedCurrent x w pass b failed
  have effects := trackerLaw _ x.tracker _ _ _ ok.tracked ok.base.bound
    live.issued.2.2.1 (b.more && !failed) (b.marked pass failed)
  refine ⟨?_, fun _ r => (pins h ok laws live failed r).2, rfl, current,
    rfl, effects, h.sweep failed, ⟨h.flushed, h.draft ok live⟩, ?_⟩
  · refine ⟨?_, ok.readers, ?_, ?_, ?_, ?_,
      fun _ r => (pins h ok laws live failed r).1, ?_, ?_, ?_⟩
    · have inventory : Inventory a.config.size y.now y.disk := by
        rw [afterStamp live]
        exact issue.records inv
      exact Sound.start inventory _
    · rw [installedSaves]
      exact ok.saves.settle _
    · rw [afterStamp live, base]
      change Pending _ _ ((x.tracker.finish _).publish _ pass.mode _ _).pending
      cases pass.mode with
      | immediate =>
        change Pending w.version.user.id x.db.clock []
        rw [live.issued.2.1]
        exact effects.2.2.1
      | deferred => exact effects.2.1
    · rw [current]
      exact fresh
    · rw [base]
      cases pass.mode with
      | immediate => exact fresh
      | deferred => exact (carried h ok laws live failed (.inr (.inl rfl)) ok.base).1
    · rw [base]
      cases pass.mode with
      | immediate => exact sys
      | deferred => exact h.fallback ok live failed
    · rw [current]
      exact fun _ => sys
    · intro _ impossible
      cases impossible
  · cases mode : pass.mode <;> rw [mode] at base <;> exact base

theorem Valid.drain (ok : Valid a x) (laws : Laws a) (idle : x.db.writer = none)
    {xs d method} (run : Drain x.window method x.disk xs d) :
    Valid a (replaceDisk x d) ∧ Survivors a x (replaceDisk x d) := by
  have result := run.safe ok.ready ok.sound.inventory
  have preserve := result.2.2.2.2 a.config.links
  have reg : ∀ s, Registered a x s → Protected x.window (userView s) →
      Registered a (replaceDisk x d) s := by
    intro s old pin
    exact ⟨old.backed.keep laws (preserve _ pin old.backed.image).1,
      old.bound, old.pending⟩
  refine ⟨⟨Sound.start result.1 _, ok.readers, ok.saves, ok.tracked,
    reg _ ok.current (.inl rfl), reg _ ok.base (.inr (.inl rfl)),
    fun _ ref => reg _ (ok.pins _ ref) (Witness.protected ref ok.readers),
    (preserve _ (.inr (.inl rfl)) ok.system).1.1,
    fun valid => (preserve _ (.inl rfl) (ok.localSystem valid)).1.1, ?_⟩, ?_⟩
  · intro w active
    have bad := idle.symm.trans active
    cases bad
  · intro s ref
    exact ⟨ref, (preserve _ (Witness.protected ref ok.readers)
      (ok.pins s ref).backed.image).1.2⟩

theorem Publication.handled (p : Publication a x w pass b failed y)
    (laws : Laws a) (ok : Valid a x) (active : x.active w) :
    Handled a x w pass b failed y := by
  cases p with
  | done h =>
    let t := install x w pass b failed
    have live := ok.writer w active
    have ready := (h.installed ok laws live failed).1.ready
    constructor
    · intro durable
      have synced : t.window.durable = t.window.latest := by
        change (install x w pass b failed).base.user.id =
          (install x w pass b failed).current.user.id
        rw [installedBase, installedCurrent, durable]
      have delivery := (h.systemQueue durable).delivered (h.cleaned ok).1.inventory
        (h.issuable ok live) ready (afterStamp live pass b failed) synced
      refine ⟨delivery, ?_⟩
      have eq : pass = .normal .immediate := by
        cases pass with
        | normal m => exact congrArg Pass.normal durable
        | epilogue => cases durable
      subst pass
      exact delivery.2.1
    · intro eq
      have base : t.window.durable = x.window.durable := by
        change (install x w pass b failed).base.user.id = x.base.user.id
        rw [installedBase, eq]
        rfl
      have source : DeferredQueue.Source b.deferred t.window.durable
          (b.plan x pass) b.finalWork.disk := by
        rw [base]
        exact h.deferredQueue eq
      have delivery := source.delivered (h.cleaned ok).1.inventory (h.issuable ok live)
        ready (afterStamp live pass b failed)
      subst pass
      cases failed with
      | true => rfl
      | false => exact ⟨delivery, delivery.2.1⟩

theorem Installed.drain (start : Installed a x w pass b failed y)
    (ok : Valid a x) (laws : Laws a) (idle : y.db.writer = none)
    {m xs d} (run : Drain y.window m y.disk xs d) :
    Installed a x w pass b failed (replaceDisk y d) := by
  let ⟨installed, kept, eq, head, track, effects, callbacks, flushed, base⟩ := start
  let ⟨after, stays⟩ := installed.drain laws idle run
  have table : Frame a.config.links (seed y.current.user.root)
      y.store d.arena.store :=
    ((run.safe installed.ready installed.sound.inventory).2.2.2.2
      a.config.links _ (.inl rfl) installed.current.backed.image).1.2.1
  rw [head] at table
  refine ⟨after, Survivors.trans ok kept stays, eq, head, track, effects, callbacks,
    ⟨flushed.1, flushed.2.trans table⟩, ?_⟩
  cases mode : pass.mode <;> rw [mode] at base <;> exact base

theorem Publication.installed (p : Publication a x w pass b failed y)
    (laws : Laws a) (ok : Valid a x) (active : x.active w) :
    Installed a x w pass b failed y := by
  have live := ok.writer w active
  have handled := p.handled laws ok active
  cases p with
  | done h =>
    have start := h.installed ok laws live failed
    cases pass with
    | epilogue => exact start
    | normal mode =>
      cases mode with
      | immediate => exact start.drain ok laws rfl (handled.1 rfl).1.2.1
      | deferred =>
        cases failed with
        | true => exact start
        | false => exact start.drain ok laws rfl (handled.2 rfl).1.2.1

theorem Installed.flushed (h : Installed a x w pass b failed y) :
    Flushed a x w y := h.2.2.2.2.2.2.2.1

theorem installLaw : InstallLaw :=
  fun _ _ _ _ _ _ _ _ laws ok active publication =>
    ⟨publication.installed laws ok active, publication.handled laws ok active⟩

end MVCC.Isolation
