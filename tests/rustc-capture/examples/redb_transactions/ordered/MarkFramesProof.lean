-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MarkLoop
import MergeFramesProof
import PoolFramesProof
import Init.Data.List.Nat.Range

namespace MVCC.MarkFrames
open TypedCalls ReaderFrames MirEvidenceBuddyMir

theorem reduce (region n i : Nat) (xs : List Slot) :
    MirView.fold (write region) (i, xs) (turns n) =
      some (i + n, xs ++ (List.range' i n).map fun d => (d, region)) := by
  induction n generalizing i xs with
  | zero => rw [List.range'_zero, List.map_nil, List.append_nil]; rfl
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, Nat.add_succ i n, ← Nat.succ_add i n]
    have eq := ih (i + 1) (xs ++ [(i, region)])
    rw [List.append_assoc] at eq
    exact eq

theorem marked {t : Call} {order : Nat} (region : Nat)
    (call : Uses body_mark (path (order + 1)) t) : Marked region order t := by
  obtain ⟨u, ok, ev⟩ := available (order + 1)
  have eq := (TypedSteps.law body_mark).2 _ |>.2 _ _ call ok
  subst u
  refine ⟨ev, completed ?_, ?_⟩
  · rw [ev, updates, List.range_eq_range']
    have done := reduce region (order + 1) 0 []
    rw [Nat.zero_add] at done
    exact done
  · intro d r
    rw [updates, List.mem_map]
    constructor
    · rintro ⟨i, mem, equal⟩
      cases equal
      exact ⟨Nat.le_of_lt_succ (List.mem_range.mp mem), rfl⟩
    · rintro ⟨below, rfl⟩
      exact ⟨d, List.mem_range.mpr (Nat.lt_succ_of_le below), rfl⟩

theorem seen {x data p a} (run : Bound x data p a) : Seen x data p a := by
  have localFree := MergeFrames.seen run.region
  refine ⟨PoolFrames.returned p run.worker, localFree, ?_⟩
  intro b q result
  rw [localFree.reply] at result
  cases result
  have same := (MergePlan.compute (a := x.bitmap) run.region.fits.size).same
  refine ⟨same, marked _ run.hint, completed ?_⟩
  rw [same, TypedCalls.same Links.law.allBuddyMir.link_releaseHelper
    BuddyCode.release.2.1 run.worker.helper]
  rfl

theorem law : Law := by
  constructor
  · intro region order
    obtain ⟨t, call, _⟩ := available (order + 1)
    exact ⟨⟨t, call⟩, fun _ => marked region⟩
  · intro x data p
    refine ⟨fun _ => seen, ?_⟩
    intro b xs t
    constructor
    · rintro ⟨a, q, run, result, eq, contents⟩
      exact ⟨(seen run).worker.result.symm.trans result, a.region, a.localFree,
        q, run.region, eq, contents⟩
    · rintro ⟨update, r, log, q, steps, eq, contents⟩
      obtain ⟨pool, called, reply⟩ := ((PoolFrames.law x data p).2.2.2 t).mp update
      obtain ⟨hint, cleared, _⟩ :=
        available ((MergePlan.free r x.bitmap (Pages.page p)).block.order + 1)
      exact ⟨⟨pool, r, log, hint⟩, q, ⟨called, steps, cleared⟩, reply, eq, contents⟩

end MVCC.MarkFrames
