-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SideWritesClient
import DirectoryHeadsProof

namespace MVCC.SideWrites
open Reclaim Isolation PublicMap
open GuardOps (State)

theorem untouched {f x s w j t} (run : Run f x s w j t) (p : Nat)
    (held : ¬Apart f x w p) : j.disk.arena.store p = x.store p := by
  induction run with
  | nil => rfl
  | step _ call separate ih =>
    cases call with
    | issue q =>
      have ne : p ≠ q := fun eq => held (separate p (.inr (by rw [eq]; rfl)))
      exact (Pages.away _ _ ne).trans ih
    | write q | free q =>
      have ne : p ≠ q := fun eq => held (separate p (.inl (congrArg some eq.symm)))
      exact (Pages.away _ _ ne).trans ih
    | defer => exact ih

theorem law : Law := by
  intro f x s w j t run
  refine ⟨?_, fun p hit => untouched run p (fun a => a.1 hit),
    fun r pending p hit => untouched run p (fun a => a.2 r pending hit)⟩
  induction run with
  | nil => exact .nil
  | step _ call _ ih => exact .step ih call

end MVCC.SideWrites
