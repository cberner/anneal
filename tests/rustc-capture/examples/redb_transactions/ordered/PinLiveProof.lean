-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PinLiveClient
import PinRunProof
import LivePinsProof
import WriterPinsProof
import PostProof

namespace MVCC.PinLive
open PublicMap GuardOps Isolation ReturnCode Reclaim TypedCalls MirEvidencePublishMir

variable {x : State} {w : Draft Rows} {b : Flush} {p : Pin}

theorem base : (post x w b p).window.durable = x.window.durable := by
  cases p <;>
    change (durable (publish x.db.header (b.close w).version .deferred)).user.id =
      (durable x.db.header).user.id <;> simp [durable, publish]

theorem members : (post x w b p).db.readers = x.db.readers := by cases p <;> rfl

theorem old (h : Ready x) : (physical x).pending = x.tracker.pending := by
  simp [physical, h.valid]

theorem pending (h : Ready x) :
    (physical (post x w b p)).pending = if p.failed then (physical x).pending
      else x.db.clock :: (physical x).pending := by
  rw [old h]
  cases p <;> simp [physical, post, complete, install, replaceDisk, Writers.finish,
    Writers.invalidate, Pass.mode, Tracker.publish, Tracker.finish, h.valid, Pin.failed]

theorem work : (post x w b p).tracker.work =
    if b.more && !p.failed then x.db.clock :: remaining x b else remaining x b := by
  cases p <;> rfl

theorem holds (h : Ready x) (id own) :
    LivePins.saved id own (post x w b p).tracker.saves.live =
      LivePins.saved id own x.tracker.saves.live := by
  have saved : (post x w b p).tracker.saves = x.tracker.saves.settle (!p.failed) := by
    cases p <;> rfl
  rw [saved, Saves.settle, LivePins.finish]
  obtain ⟨made, gone⟩ := h.unchanged rfl
  have keep : x.tracker.saves.live.filter (x.tracker.saves.kept (!p.failed)) =
      x.tracker.saves.live := by
    apply List.filter_eq_self.mpr
    intro point _
    simp [Saves.kept, made, gone]
  rw [keep]

theorem applied (h : Ready x) :
    WriterPins.register x.window.durable x.db.clock (persistent x)
      (tracker x (remaining x b)) b.more p =
        some (tracker (post x w b p) (post x w b p).tracker.work, p.failed) := by
  have pins := WriterPins.law.2 _ _ _ _ (remaining x b) (readers x x.window.durable)
    (persistent x) h.tracked h.before h.next
  have record := pins.2.2.2 b.more p
  have count : persistent (post x w b p) = persistent x := by
    unfold persistent others LivePins.other
    rw [base]
    exact holds h _ _
  unfold tracker
  rw [count, pending h, old h, base, work, record]
  unfold readers
  rw [members, holds h]
  cases p <;> simp [Pin.failed]

theorem refs (h : Ready x) (id) :
    ReaderCounts.total (post x w b p).db.readers (others (post x w b p)) id =
      ReaderCounts.total x.db.readers (others x) id +
        if id = x.window.durable ∧ p.failed = false then 1 else 0 := by
  simp only [ReaderCounts.total, others, LivePins.other, members, holds h, base, pending h]
  by_cases eq : id = x.window.durable
  · cases p <;> simp [eq, Pin.failed, Nat.add_left_comm, Nat.add_assoc, Nat.add_comm]
  · simp [eq]

theorem law : Law := by
  intro x w b p t h call
  have observed := ((PinRun.law.1 b.more p).2.1 _).mp call
  refine ⟨observed, ?_, (PinRun.law.2.2 _ _ _ _ _).trans (and_iff_right call),
    ?_, base, pending h, work, applied h, refs h⟩
  · have link := Links.law.allPublishMir.link_register
    obtain ⟨log, found⟩ := TypedCalls.bind (postLaw.1 p b.more)
    rw [← WriterPins.linked, link.events] at found
    rw [link.events]
    exact played link found call
  · rw [old h]
    exact h.tracked.fresh h.next

end MVCC.PinLive
