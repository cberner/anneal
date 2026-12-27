-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Install
import CleanupProof
import OutcomeProof

namespace MVCC.Isolation
open Reclaim

variable {M : Type} {a : Api M} {x : World M} {w : Draft M}
  {pass : Pass} {b : Flush} {s : Snapshot M} {failed : Bool}

namespace Prepared

theorem cleaned (h : Prepared a x w pass b) (ok : Valid a x) :
    Cleaned a.config (prepare x w a pass b.present) x.db.clock x.work b.finalWork :=
  h.ops.safe ok.ready ok.sound

theorem sweep (h : Prepared a x w pass b) (failed : Bool) :
    Sweep a x w pass b failed := by
  refine ⟨⟨h.hints, ReturnCode.postLaw.2.1 _ _, ?_⟩, h.ops.callbacks, ?_⟩
  · intro pin
    exact ⟨ReturnCode.postLaw.1 pin _, fun _ =>
      Outcome.fromBarrier _ _ _ (.register pin)⟩
  intro purge eq
  subst pass
  have filled := h.swept rfl
  refine ⟨filled, ?_⟩
  have flag := CommitCode.extraCommit.2.1 b.extracted
  cases pages : b.extracted with
  | nil => exact False.elim (filled pages)
  | cons p ps =>
    rw [pages] at flag
    have paths := CommitCode.extraCommit.2.2.2 (decide (purge ≠ sentinel)) p ps
    refine ⟨flag, ?_, ?_⟩
    · cases failed
      · exact paths.2.2
      · exact paths.2.1
    · intro pin matchPin
      rw [Outcome.saved, matchPin]
      rfl

theorem issuable (h : Prepared a x w pass b) (ok : Valid a x)
    (live : Writing a x w) :
    Issuable x.now (b.plan x pass) b.finalWork.disk b.finalWork.ledger := by
  have sound := (h.cleaned ok).1
  exact ⟨live.issued.2.2.1, live.fromPast, sound.epoch, sound.privatePages,
    sound.transferred, h.retires, h.onlySystem⟩

theorem needsData (x : World M) (w : Draft M) (a : Api M)
    (pass : Pass) (b : Flush) (s : Snapshot M) :
    Required (prepare x w a pass b.present).irreversible (userView s) := by
  cases pass with
  | normal mode =>
    cases mode with
    | immediate => exact .inl rfl
    | deferred => exact True.intro
  | epilogue => exact True.intro

theorem input (h : Prepared a x w pass b) (ok : Valid a x)
    (live : Writing a x w) :
    Unchanged a.config.links x.disk b.finalWork.disk (userView x.source) :=
  (h.cleaned ok).2.2 _
    ⟨needsData _ _ _ _ _ _, .inr ⟨rfl, rfl⟩⟩ live.source.image

-- Close the private draft before running system work. A read through
-- it can hit either an unpublished page or a shared source page, even
-- on the same path. Both still have their original contents.
theorem draft (h : Prepared a x w pass b) (ok : Valid a x)
    (live : Writing a x w) :
    Frame a.config.links (seed w.version.user.root) x.store
      b.finalWork.disk.arena.store := by
  intro p reach
  cases h.data p reach with
  | inl own => exact ((h.cleaned ok).2.1 p ⟨reach, own.1⟩ own.1).2
  | inr old => exact (h.input ok live).2.1 p old.2

theorem lineage (h : Prepared a x w pass b) (ok : Valid a x)
    (live : Writing a x w) :
    Lineage a.config.links x.now (b.plan x pass) b.finalWork.disk
      b.finalWork.ledger (userView w.version.user) := by
  have source := h.input ok live
  apply inherited source.1
  refine ⟨rfl, rfl, live.issued.2.1, ?_⟩
  intro p path
  have before := (h.draft ok live).back path
  cases h.data p before with
  | inl own => exact .inl ⟨((h.cleaned ok).2.1 p ⟨before, own.1⟩ own.1).1, own.2⟩
  | inr old => exact .inr ⟨old.1, source.2.1.forward old.2⟩

theorem latest (h : Prepared a x w pass b) (laws : Laws a) (ok : Valid a x)
    (live : Writing a x w) (failed : Bool) :
    Backed a (install x w pass b failed).disk w.version.user := by
  have tree := live.tree
  rw [h.flushed] at tree
  exact ⟨laws.frame _ _ _ _ tree.2 (h.draft ok live),
    (h.issuable ok live).current (h.cleaned ok).1.inventory (h.lineage ok live)⟩

theorem keep (h : Prepared a x w pass b) (laws : Laws a) (ok : Valid a x)
    (live : Writing a x w) (failed : Bool)
    (pin : Protected x.window (userView s)) (old : Registered a x s) :
    Backed a (install x w pass b failed).disk s ∧
      Preserves a.config.links (seed s.root) x.store
        (install x w pass b failed).store := by
  have stays := (h.cleaned ok).2.2 _ ⟨needsData _ _ _ _ _ _, .inl pin⟩ old.backed.image
  have still : Image a.config.links (install x w pass b failed).disk (userView s) :=
    (h.issuable ok live).retained old.bound stays.1
  exact ⟨old.backed.keep laws ⟨still, stays.2⟩, stays.2⟩

theorem fallback (h : Prepared a x w pass b) (ok : Valid a x)
    (live : Writing a x w) (failed : Bool) :
    Image a.config.links (install x w pass b failed).disk (systemView x.base) := by
  have need : Required (prepare x w a pass b.present).irreversible
      (systemView x.base) := by
    cases pass with
    | normal mode =>
      cases mode with
      | immediate => exact .inr (Nat.le_refl _)
      | deferred => exact True.intro
    | epilogue => exact True.intro
  have stayed := (h.cleaned ok).2.2 _ ⟨need, .inl (.inr (.inl rfl))⟩ ok.system
  exact (h.issuable ok live).retained ok.base.bound stayed.1

end Prepared

end MVCC.Isolation
