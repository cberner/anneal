-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsFinish
public import InsWide
public import InsFinalCall
public import InsRelease
public import InsFacts

@[expose] public section

namespace Insert.Tail

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


variable {s start : StateTb} {f : Inspect} {raw : Bytes} {rows : List Anneal.Redb.Entry}
    {ac k v : Pad}

/-- The third and fourth guards. First check the sum in u64 against
u32::MAX, then compare the delta with remaining page bytes. Both exits
retire all three promoted locals and restore the caller's allocations. -/
theorem finish (facts : Facts f.d raw rows) (book : Book start s [ac,k,v])
    (own : Inspect.Owner s start.mem.nextAllocId f.d.fmt raw rows.length) :
    let used := Space.occupied f.d.fmt rows
    let free := raw.length - used
    let e : Tail := ⟨f,start.mem.nextAllocId,free⟩
    Result start.callerMem (e.ready s)
      (if 4294967295 < used + e.extra then false else decide (e.extra ≤ free)) := by
  let used := Space.occupied f.d.fmt rows
  let free := raw.length - used
  let e : Tail := ⟨f,start.mem.nextAllocId,free⟩
  let ⟨u,actual,keep⟩ := occupied (e := e) own facts.page facts.fit facts.size book.current.below
  have branch := actual.thenDo (e.guard32 u facts.sum)
  have last := book.stable keep
  let mode := Mode.late k v
  change Result start.callerMem (e.ready s)
    (if 4294967295 < used + e.extra then false else decide (e.extra ≤ free))
  cases Decidable.em (4294967295 < used + e.extra) with
  | inl high =>
    rw [decide_eq_true high] at branch
    rw [ite_eq_left high]
    exact (mode.close f false false last).before (branch.thenDo (e.tooLarge u))
  | inr low =>
    rw [decide_eq_false low] at branch
    rw [ite_eq_right low]
    exact (mode.close f (decide (e.extra ≤ free)) true last).before
      (branch.thenDo (e.answer u facts.extra facts.free))

end Insert.Tail
