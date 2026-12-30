-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SweepRecordsClient
import ProcessFramesProof
import HorizonFramesProof

namespace MVCC.SweepRecords
open Reclaim Isolation Driver Loops SweepPlan

variable {M : Type} {x : World M} {m s stop b a}

theorem scheduled (w : Window) (data : List Row) (hi : Nat) (last rows) :
    plan w .deferred .data data hi last rows =
      some (ProcessLines.batch (ProcessLines.selected (Cutoff.lower w hi) hi rows)) := by
  induction rows generalizing last with
  | nil => rfl
  | cons r rs ih =>
    rw [plan, schedule, within, ProcessLines.selected]
    split
    · change (plan w .deferred .data data hi (some r.key.id) rs).map
        (fun t => Batch.mk (r.pages :: t.chunks) (r.key.id :: t.ids)) = _
      rw [ih]
      rfl
    · exact ih last

theorem planned (x : World M) (m : Durability) (a : Stack) :
    both x.window x.db.clock m a.data a.system = batches x m a := by
  have eq := HorizonFrames.high x.window (phase x m)
  unfold phase at eq
  rw [both, eq, Option.bind_some]
  cases m with
  | immediate => rfl
  | deferred =>
    rw [scheduled]
    rfl

theorem applied (s : Unpersisted.State) {d u} (stop)
    (run : batches x m a = some (d, u)) :
    perform m s (NativeSweep.before m d u stop) = execute x s a.data d u stop m := by
  cases m with
  | immediate => rfl
  | deferred =>
    rw [batches, entries, Option.bind_some] at run
    obtain ⟨v, _, matchPair⟩ := Option.map_eq_some_iff.mp run
    cases matchPair
    cases stop <;> exact ProcessLines.performed _ _ _

theorem available (x : World M) (s : Unpersisted.State) (data : List Row) (m) :
    (∃ t, Call x s data m t) ∧ ∀ t, Call x s data m t → Checked x s data m t := by
  cases m with
  | immediate =>
    refine ⟨⟨none, trivial⟩, ?_⟩
    intro t run
    cases t
    · trivial
    · cases run
  | deferred =>
    obtain ⟨_, ⟨t, ran⟩, seen⟩ := ProcessFrames.law s (lo x) (hi x .deferred) data
    refine ⟨⟨some t, ran⟩, ?_⟩
    intro u run
    cases u
    · cases run
    · exact seen _ run

theorem seen (run : Bound x m s stop b a) : Seen x m s stop b a := by
  obtain ⟨d, u, out, plan, done, eq⟩ := run.complete
  have scheduled := (planned x m a).trans plan
  have calls := (applied s.pending stop plan).trans done
  exact ⟨(HorizonFrames.law _ _).2 _ run.limit, (available _ _ _ _).2 _ run.process,
    ⟨d, u, out, scheduled, calls, eq⟩, a.source, a.data, a.system, d, u, out, run.read,
    scheduled, calls, eq⟩

theorem checked (run : NativePrepare.Scanned x m s stop b) :
    ∃ a, Bound x m s stop b a := by
  obtain ⟨raw, data, system, d, u, out, loaded, plan, done, eq⟩ := run
  obtain ⟨t, limit⟩ := (HorizonFrames.law x.window (phase x m)).1
  obtain ⟨v, op⟩ := (available x s.pending data m).1
  let a := Stack.mk raw data system t v
  have planned := (planned x m a).symm.trans plan
  have calls := (applied s.pending stop planned).symm.trans done
  exact ⟨a, loaded, limit, op, d, u, out, planned, calls, eq⟩

theorem iffScanned : NativePrepare.Scanned x m s stop b ↔ ∃ a, Bound x m s stop b a :=
  ⟨checked, fun h => by obtain ⟨_, ok⟩ := h; exact (seen ok).supplied⟩

theorem interrupted {e} : Interrupted x s e b ↔ NativePrepare.Interrupted x s e b := by
  unfold Interrupted NativePrepare.Interrupted
  cases Loops.stage e with
  | skipped => exact Iff.rfl
  | failed => exact exists_congr fun _ => iffScanned.symm
  | finished => exact iffScanned.symm

theorem law : Law :=
  fun _ _ _ _ => ⟨fun _ _ => ⟨iffScanned, fun _ => seen⟩, fun _ => interrupted⟩

end MVCC.SweepRecords
