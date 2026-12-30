-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderExampleClient
import OpenImageProof
import SnapshotDatabase

namespace MVCC.ReaderExample
open GuardOps ReaderLive
open SnapshotSchedule (file)
open SnapshotDatabase (world service)

variable {x : State} {f : PublicMap.File} {s : ServiceOps.State}

theorem run (live : LiveDriver.Law) (ready : LiveDriver.Ready f x s)
    (present : x.current.user.root.isSome = true)
    (fits : count x + persistent x < 18446744073709551615) (ok : Bool) :
    ∃ i : OpenImage.Sample, ∃ stack, OpenImage.Started x i (.build ok) ∧
      OpenImage.Returned f x s i (.build ok) stack := by
  let r : ReadService.Replies := ⟨false, false, !ok⟩
  have result : r.attempt x = .build ok := by
    unfold ReadService.Replies.attempt
    rw [present]
    cases ok <;> rfl
  obtain ⟨i, start⟩ := ((OpenImage.law live).1 x (.build ok)).mpr ⟨.inl present, fits⟩
  have completed := (OpenImage.law live).2 _ _ _ x i r
  rw [result] at completed
  obtain ⟨stack, call⟩ := (completed start).2.2 f s ready
  exact ⟨i, stack, start, call⟩

theorem cancelled (live : LiveDriver.Law) (ready : LiveDriver.Ready f x s)
    (present : x.current.user.root.isSome = true) (clean : persistent x = 0)
    (fits : count x + persistent x < 18446744073709551615) : Cancelled f x s (count x == 0) := by
  obtain ⟨i, stack, start, call⟩ := run live ready present fits false
  have begun := start.2
  have actual := call.inner
  cases h : i.nested with
  | tracker | state => rw [h] at begun; cases begun
  | build v =>
    rw [h] at actual begun
    have first : BuildImage.Started x false v := begun
    cases last : v.cleanup with
    | none => exact False.elim (BuildImage.Client.necessary first last)
    | some drop =>
      cases e : stack.stage with
      | tracker | state => rw [e] at actual; cases actual
      | build b =>
        rw [e] at actual
        have closed := (show BuildImage.Bound x false v b from actual).unwind
        rw [last] at closed
        cases saved : b.cleanup with
        | none => rw [saved] at closed; cases closed
        | some t =>
          rw [saved] at closed
          have release : ReleaseImage.Bound drop (count x) (persistent x) t := closed
          have removed := release.removed
          rw [clean] at removed
          exact ⟨i, stack, v, drop, start, call, h, last, release.unlocked, removed,
            call.failure (fun eq => nomatch eq)⟩

theorem law (live : LiveDriver.Law) : Law := by
  have init : LiveDriver.Ready file world service :=
    ⟨SnapshotDatabase.initial, fun _ active => by cases active⟩
  have fits : count world + persistent world < 18446744073709551615 :=
    show 0 < 18446744073709551615 from by decide
  obtain ⟨i, stack, started, called⟩ := run live init rfl fits true
  have next : LiveDriver.Ready file world.acquire service := called.outer.live.after
  exact ⟨file, world, service, init, rfl, rfl, cancelled live init rfl rfl fits,
    i, stack, started, called, next, rfl,
    cancelled live next rfl rfl (show 1 < 18446744073709551615 from by decide)⟩

end MVCC.ReaderExample
