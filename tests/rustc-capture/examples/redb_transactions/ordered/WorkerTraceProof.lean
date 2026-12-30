-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WorkerTraceClient

namespace MVCC.WorkerTrace
open Flow TypedCalls ReturnCode
open MirView (Trail observe)

variable {log : List Event} {name : String}

theorem receiver (port : signals name = true) :
    invoked (log.filter keep) name = invoked log name := by
  apply Bool.eq_iff_iff.mpr
  unfold invoked
  rw [List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨e, inside, hit⟩
    exact ⟨e, (List.mem_filter.mp inside).1, hit⟩
  · rintro ⟨e, inside, hit⟩
    refine ⟨e, List.mem_filter.mpr ⟨inside, ?_⟩, hit⟩
    cases e with
    | call i path args =>
      change (path == name) = true at hit
      cases eq_of_beq hit
      simp only [keep, port, Bool.true_or]
    | _ => cases hit

theorem tail (l : Trail) (v : Value) (xs : List Event) :
    ((observe l (xs ++ [.returned v])).filter keep).getLast? =
      (observe l (xs ++ [.returned v])).getLast? := by
  induction l generalizing xs with
  | start =>
    rw [observe, id_eq, List.filter_append, List.getLast?_concat,
      show [.returned v].filter keep = [.returned v] from rfl, List.getLast?_concat]
  | snoc _ pc env action ih =>
    rw [observe]
    cases MirView.visible pc env action with
    | none => exact ih xs
    | some e => exact ih (e :: xs)

theorem last (t : Call) :
    (t.events.filter keep).getLast? = t.events.getLast? :=
  tail t.log _ []

theorem subset {f : Event → Bool} (h : (log.filter keep).any f = true) : log.any f = true := by
  obtain ⟨e, inside, found⟩ := List.any_eq_true.mp h
  exact List.any_eq_true.mpr ⟨e, (List.mem_filter.mp inside).1, found⟩

theorem error {i : Nat} (ok : broke (log.filter keep) i = true) : broke log i = true := by
  unfold broke at ok ⊢
  rw [Bool.and_eq_true] at ok ⊢
  exact ⟨subset ok.1, subset ok.2⟩

def residual (log : List Event) (ret : Nat) (e : Event) :=
  match e with
  | .call k "core::ops::FromResidual::from_residual" [.field (.result b) 0] =>
    k == ret && broke log b
  | _ => false

theorem forwarded {ret} (ok : (log.filter keep).any (residual (log.filter keep) ret) = true) :
    log.any (residual log ret) = true := by
  obtain ⟨e, inside, found⟩ := List.any_eq_true.mp ok
  refine List.any_eq_true.mpr ⟨e, (List.mem_filter.mp inside).1, ?_⟩
  unfold residual at found ⊢
  split at found
  · rw [Bool.and_eq_true] at found ⊢
    exact ⟨found.1, error found.2⟩
  · cases found

theorem returned {t : Call} {failed}
    (saw : reply (t.events.filter keep) = some failed) : reply t.events = some failed := by
  unfold reply at saw ⊢
  rw [last] at saw
  split at saw
  · exact saw
  · rename_i ret _
    change (if (t.events.filter keep).any (residual (t.events.filter keep) ret)
      then some true else none) = some failed at saw
    split at saw
    · rename_i h
      change (if t.events.any (residual t.events ret) then some true else none) = some failed
      rw [forwarded h, ite_eq_left rfl]
      exact saw
    · cases saw
  · cases saw

theorem law : Law := by
  intro t r saw
  unfold inspect at saw ⊢
  rw [receiver (name := PublishMir.publish.path) rfl,
    receiver (name := PublishMir.barrier.path) rfl,
    receiver (name := CommitMir.epilogue.path) rfl,
    receiver (name := StartMir.reserve.path) rfl] at saw
  cases eq : reply (t.events.filter keep) with
  | none => rw [eq] at saw; cases saw
  | some failed =>
    rw [eq] at saw
    rw [returned eq]
    exact saw

end MVCC.WorkerTrace
