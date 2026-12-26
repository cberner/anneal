-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PlanRequired

@[expose] public section

namespace Removals.Plan

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState

open Search (Grows)
open Search.U64 (Safe Progress Advance)

namespace Frame

open Search (Fits)

variable {s t v : StateTb} {n b p : Nat}

theorem close_bytes (f : Frame) (k : Link) (n b p : Nat) (safe : Safe s)
    (base : Preserve s t) (top : Top t s.nextFrameId s.tbState.frames)
    (done : PairLive f t v) (size : Fits (f.occupancy n b)) :
    ∃ w, Steps f.prog (byteExit (f.childLink k s n b p) v n b (f.occupancy n b)
      t.mem.nextAllocId (t.mem.nextAllocId + 1)) (f.queryReturn k w n b p) ∧ Progress s w := by
  let st := byteExit (f.childLink k s n b p) v n b (f.occupancy n b)
    t.mem.nextAllocId (t.mem.nextAllocId + 1)
  let slots := lastSlots t.mem.nextAllocId (t.mem.nextAllocId + 1) n b (f.occupancy n b)
  have ready : Stable v st := overlay _ _
  have both : PairLive f t st := done.keep ready.toPreserve
    (ready.frames.trans done.frames) (.refl _)
  let ⟨w,cleaned,next⟩ := both.clean_slots safe base top n b (f.occupancy n b)
  have ret : evalStepTbWithState f.prog {} 0 st =
      retDirect st s.nextFrameId slots k 8 1 6 body_8.locals (f.waiting n b p unset)
        f.emptyQuery unsigned (usize (f.occupancy n b)) .none := by rfl
  refine ⟨w,Steps.one ?_,next⟩
  change evalStepTbWith f.prog {} 0 st = _
  unfold evalStepTbWith
  rw [ret]
  unfold retDirect slots
  rw [cleaned]
  dsimp only
  have write : writePlaceTb body_8.locals (f.waiting n b p unset) f.emptyQuery w
      (localPlace 6) unsigned (usize (f.occupancy n b)) .none =
        .ok (f.waiting n b p (word (f.occupancy n b)),f.emptyQuery,w) :=
    write_at size.valid rfl rfl rfl rfl
  rw [write]

theorem required (f : Frame) (k : Link) (p : Nat)
    (safe : Safe s) (below : Below s.nextFrameId s.tbState.frames)
    (hn : Fits n) (hb : Fits b) (size : Fits (f.occupancy n b)) :
    ∃ w, Steps f.prog (f.queryEntry k s n b p) (f.queryReturn k w n b p) ∧ Progress s w := by
  let ⟨called,base,top⟩ := f.enter_bytes k p below hn hb
  let ⟨v,ran,done⟩ := f.required_bytes (f.childLink k s n b p) (safe.enter base top).fresh
    top.below hn size
  let ⟨w,left,after⟩ := f.close_bytes k n b p safe base top done size
  exact ⟨w,(f.setup k s p hn hb).thenDo (called.thenDo (ran.thenDo left)),after⟩

end Frame
end Removals.Plan
