-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PlanThreshold

@[expose] public section

namespace Removals.Plan

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState

open Search.U64 (Safe Progress)

namespace Frame

/-- A nonempty deletion produces disposition 1 (merge) or 2 (rebuild).
Both paths consume the size-check result and the same two width slots. -/
theorem disposition_step (f : Frame) (s : StateTb) (n b : Nat)
    (ptr : PtrVal) (tag : TbTagVal) (merge : Bool) :
    Steps f.prog (f.choose s n b ptr tag merge)
      (f.decided s n b (if merge then 1 else 2) (live (.ptr ptr)) tag) := by
  cases f with
  | mk kind _ _ _ _ _ _ _ _ =>
    cases kind <;> cases merge <;> (
      refine Steps.move rfl ?_
      refine Steps.move rfl ?_
      refine Steps.move rfl ?_
      refine Steps.move rfl ?_
      refine Steps.move rfl ?_
      refine Steps.move rfl ?_
      refine Steps.move rfl ?_
      refine Steps.move rfl ?_
      exact Steps.move rfl (Steps.one rfl))

/-- Resume at the exact MIR successor of PageAllocator::get_page_size.
No Merge/Rebuild predicate is assumed. Its value is computed by the
captured threshold call, including both offset tables, the payload
charge and integer division of the page size. -/
theorem suffix (f : Frame) (ptr : PtrVal) (tag : TbTagVal)
    {s : StateTb} {fmt : Layout} {n b : Nat}
    (safe : Safe s) (below : Below s.nextFrameId s.tbState.frames)
    (key : fmt.keyWidth = f.width) (val : fmt.valueWidth = f.width)
    (hn : n < Retained.limit) (hp : fmt.pageSize < Retained.limit)
    (bound : leafBytes fmt n b < Retained.limit) :
    ∃ z, Progress s z ∧ Steps f.prog (f.afterService s n b ptr tag fmt.pageSize)
      (f.finished z n (if leafBytes fmt n b < Nat.div fmt.pageSize 3 then 1 else 2)
        (live (.ptr ptr)) tag) := by
  have bytes : leafBytes fmt n b = f.occupancy n b := by unfold leafBytes; rw [key,val]
  rw [bytes] at bound
  rw [bytes]
  have hb : Search.Fits b := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) bound
  let k := f.continuation s n b ptr tag
  let merge := decide (f.occupancy n b < Nat.div fmt.pageSize 3)
  let ⟨call,base,top⟩ := f.enter_threshold ptr tag below hn hb hp
  let ⟨w,run,after⟩ := f.required k fmt.pageSize (safe.enter base top) top.below hn hb bound
  let ⟨z,ret,progress⟩ := f.exit_threshold n b fmt.pageSize ptr tag merge after base top
  refine ⟨z,progress,?_⟩
  refine call.thenDo (run.thenDo ((f.div_guard k w hp bound).thenDo
    ((f.compare k w hp bound).thenDo (ret.thenDo ((f.disposition_step z n b ptr tag merge).thenDo ?_)))))
  unfold merge
  cases Decidable.em (f.occupancy n b < Nat.div fmt.pageSize 3) with
  | inl yes =>
    rw [ite_eq_left yes,decide_eq_true yes]
    exact f.finish z b (live (.ptr ptr)) tag hn rfl
  | inr no =>
    rw [ite_eq_right no,decide_eq_false no]
    exact f.finish z b (live (.ptr ptr)) tag hn rfl

end Frame
end Removals.Plan
