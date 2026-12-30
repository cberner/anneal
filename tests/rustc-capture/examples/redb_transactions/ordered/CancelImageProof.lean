-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CancelImageClient
import UndoImageProof
import CancelRunProof
import CancelCallsProof

namespace MVCC.CancelImage
open Writers CancelRun

theorem available (leak old why q) :
    ∃ i : Calls TagImage.Memory, Started i leak old why q := by
  have first : (enter leak (input why q)).passes := by
    cases why with
    | explicitAbort => exact CancelRun.Client.stop _
    | poisoned => exact CancelRun.Client.poisoned _ _
    | implicitDrop => exact CancelRun.Client.cleanup _ _ _
  have last : (exit (input why q)).passes := by
    cases why with
    | implicitDrop => exact UndoRun.Client.latch _
    | _ => exact CancelRun.Client.cleanup _ _ _
  obtain ⟨_, call⟩ := TagImage.available _ first
  obtain ⟨_, finish⟩ := TagImage.available _ last
  cases h : CancelCalls.skip (input why q) with
  | true => exact ⟨⟨_, _, none⟩, call, finish, h⟩
  | false =>
    obtain ⟨inner, undo⟩ := UndoImage.available old q
    exact ⟨⟨_, _, some inner⟩, call, finish, h, undo⟩

variable {M : Type} {i : Calls M} {why : Cause} {leak : Leak} {old : Bool}
  {q : UndoImage.Request} {ps : List Nat} {s : CancelCalls.Stack}

theorem nested {u : Option (UndoImage.Calls M)} {z}
    (start : Undo old why q u) (raw : CancelCalls.Undo old ps (input why q) z) :
    Done old why q ps u z := by
  unfold CancelCalls.Undo at raw
  cases u with
  | none =>
    have skip : CancelCalls.skip (input why q) = true := start
    rw [skip] at raw
    cases z with
    | none => exact skip
    | some => cases raw
  | some u =>
    rw [start.1] at raw
    cases z with
    | none => cases raw
    | some => exact UndoImage.applied start.2 raw

theorem applied (start : Started i leak old why q)
    (raw : CancelCalls.Bound leak old ps (input why q) s) :
    Applied i leak old why q ps s := by
  have done := (CancelRun.bound _ _ _ _ _).mp raw
  have law := issued leak (input why q)
  have link := Links.law.allFinishMir
  refine ⟨?_, ?_, nested start.undo raw.undo, raw, CancelCalls.seen raw⟩
  · cases why with
    | explicitAbort => exact TagImage.bound link.link_abort law.1 start.call done.called
    | poisoned => exact TagImage.bound link.link_checkedCommit law.1 start.call done.called
    | implicitDrop => exact TagImage.bound link.link_dropTx law.1 start.call done.called
  · cases why with
    | implicitDrop => exact TagImage.bound link.link_checkLatch law.2 start.exit done.dropped
    | _ => exact TagImage.bound link.link_dropTx law.2 start.exit done.dropped

theorem skipped {a : UndoImage.Request} (h : CancelCalls.skip (input why a) = true) :
    a.io = true := by
  cases why with
  | implicitDrop => exact h
  | _ => cases h

theorem fixed {a : UndoImage.Request} (start : Started i leak old why q)
    (other : Started i leak old why a) : input why a = input why q := by
  have one := start.undo
  have two := other.undo
  cases eq : i.undo with
  | none =>
    rw [eq] at one two
    have x := skipped (why := why) (a := q) one
    have y := skipped (why := why) (a := a) two
    simp [input, UndoImage.Request.change, x, y]
  | some u =>
    rw [eq] at one two
    obtain ⟨x, y⟩ := (UndoImage.law.2 _ _ _ _ one.2).2 a two.2
    simp only [input, x, y]

theorem law (driver : LiveDriver.Law) : Law := by
  refine ⟨available, ?_⟩
  intro M i leak old why q start
  refine ⟨?_, fun _ => fixed start, ?_⟩
  · intro ps
    obtain ⟨_, raw⟩ := CancelCalls.available leak old ps (input why q)
    exact ⟨_, applied start raw⟩
  · intro f x s a t ready actual mark service
    subst leak old
    obtain ⟨z, raw⟩ := CancelCalls.available x.db.leak x.db.repair a.order (input why q)
    have legal : CancelLive.Legal f x s (a.attach z) (input why q) t :=
      ⟨service.live, service.before, service.unwind, raw⟩
    have run : LiveDriver.Invoke f x s ((a.attach z).endAt x (input why q))
        { s with alloc := t } (.cancel (a.attach z) (input why q)) :=
      ⟨t, legal, rfl, rfl⟩
    exact ⟨z, applied start raw, run, ((driver f).2 x s ready).1 _ _ _ run⟩

end MVCC.CancelImage
