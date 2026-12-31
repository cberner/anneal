-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutConsume

namespace MutCursor
open Spec
open Scan (Data absent flag)

variable {a : Profile} {i j : Image} {h : Home} {desc : Bool} {xs : List Entry}
  {q : Gap Bytes}

theorem Pending.consume {root res out t log reseek}
    (p : Pending a i h desc xs) (key : ResumeKey (h.live desc xs) q)
    (finish : Complete root q reseek res out t log) :
    Body .flush (h.cursor i desc xs) [flag reseek] out t
      (flushLog a i h desc xs res root ++ log) :=
  consume_run (p.anchored.plan desc xs) key.bound finish i.root (keyCopy h.back.head?)
    xs.length (fun zero => p.nonempty (List.eq_nil_of_length_eq_zero zero))

-- The failed splice has consumed the saved run. Poison the transaction
-- on finalization, including a second attempt after a prior error.
theorem Pending.loss (p : Pending a i h desc xs) :
    LostRun a i h desc xs := by
  obtain ⟨k, key⟩ := p.key
  intro e root s log
  have failure : ∀ reseek, Body .flush s [flag reseek] e.result (lost root) log := by
    intro reseek
    have ran := p.consume (root := root) key (.failed reseek e)
    rw [List.append_nil] at ran
    exact ran
  refine ⟨Run.returns (applied (failure true)), ?_, ?_⟩
  · intro failed
    exact (finalization s failed _ log).2 e (ended (failure false))
  · exact (finalization (lost root) true _ []).2 prior
      (ended (prior_failure root false))

theorem Pending.flushed (p : Pending a i h desc xs)
    (valid : Valid a j) (resume : ResumeAt a j (h.live desc xs) q) :
    Flushed a i j h desc xs q := by
  unfold Flushed
  intro s start log
  refine ⟨resume, ?_, ?_⟩
  · intro failed
    have done := p.consume (root := j.root) resume.1 .finished
    rw [List.append_nil] at done
    have final := (finalization start failed (clean j.root absent) log).1 (ended done)
    change Finished start failed accepted (clean j.root absent) (log ++ []) at final
    rw [List.append_nil] at final
    exact final
  · intro allow e
    cases search valid q allow e with
    | inl ok =>
      obtain ⟨pos, l, r, tail, arrived, path, cut⟩ := ok
      obtain ⟨rfl, rfl⟩ := resume.2.2.1.unique cut (resume.2.2.2.symm.trans path.rows)
      have ran := p.consume (root := j.root) resume.1 (.found (arrived.ran absent))
      have actual := applied ran
      exact .inl ⟨pos, tail, arrived, path, Run.returns actual⟩
    | inr error =>
      obtain ⟨tail, failed⟩ := error
      have ran := p.consume (root := j.root) resume.1 (.denied e (failed.ran absent))
      have actual := applied ran
      exact .inr ⟨tail, failed, Run.returns actual⟩

theorem flushing : Flushing := by
  intro a i h desc xs p
  refine ⟨ends _, p.loss, ?_⟩
  intro b d supply
  obtain ⟨j, result⟩ := p.install supply
  obtain ⟨q, key⟩ := p.key
  exact ⟨j, q, result, p.flushed result.2.2.2.2.2.2.1 (p.target supply result key)⟩

end MutCursor
