-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PlanOffsets
public import PlanRetire

@[expose] public section

namespace Removals.Plan

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState

open Anneal.MirSymExec.V2.ProgramExec
open Search (Grows)
open Search.U64 (Safe Progress Advance)

namespace Frame

open Search (Fits keyBase)

variable {s : StateTb}

abbrev col (f : Frame) (k : Link) (n b : Nat) (prior : Option Nat) : Column :=
  ⟨f,k,n,b,prior⟩

abbrev byteArgs (f : Frame) (n b : Nat) := [usize n,usize b,f.widthVal,f.widthVal]
abbrev byteTags (f : Frame) := [TbTagVal.none,.none,f.widthTag,f.widthTag]

noncomputable abbrev byteEntry (f : Frame) (k : Link) (s : StateTb) (n b : Nat) :=
  k.atPc s 13 0 0 (initLocalsLoop body_13 (f.byteArgs n b) 0 body_13.locals)
    (tbInitCallLocalTags body_13.argumentCount f.byteTags 0 body_13.locals)

abbrev byteExit (k : Link) (s : StateTb) (n b result i j : Nat) :=
  k.atPc s 13 15 4 (lastSlots i j n b result) (List.replicate 24 .none)

theorem start (f : Frame) (k : Link) (s : StateTb) (n b : Nat) :
    Steps f.prog (f.byteEntry k s n b) ((f.col k n b none).beginRead s 4) :=
  Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.one rfl))))

theorem between (f : Frame) (k : Link) (s : StateTb) (n b x i : Nat) :
    Steps f.prog ((f.col k n b none).ending s x i) ((f.col k n b (some i)).beginRead s x) :=
  Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.one rfl))))

theorem finish_bytes (f : Frame) (k : Link) (s : StateTb) (n i j : Nat)
    {b x : Nat} (stop : Fits (x + b)) :
    Steps f.prog ((f.col k n b (some i)).ending s x j) (byteExit k s n b (x+b) i j) := by
  have start : Fits x := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) stop
  have payload : Fits b := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) stop
  have add := Fits.add start payload stop
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl payload.valid rfl rfl rfl rfl) ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (Search.binary (.inr rfl) rfl rfl add) stop.pair rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl stop.valid rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl stop.valid rfl rfl rfl rfl) ?_
  exact Steps.one rfl

abbrev occupancy (f : Frame) (n b : Nat) :=
  4 + offsets f.width n + offsets f.width n + b

/-- Complete required_bytes, including the second borrow after the first
payload check. The two promoted arguments are still live at the return
terminator and are released by the caller's cleanup step. -/
theorem required_bytes (f : Frame) (k : Link) {n b : Nat}
    (fresh : Fresh s.mem) (below : Below s.nextFrameId s.tbState.frames)
    (count : Fits n) (size : Fits (f.occupancy n b)) :
    ∃ v, Steps f.prog (f.byteEntry k s n b)
      (byteExit k v n b (f.occupancy n b) s.mem.nextAllocId (s.mem.nextAllocId+1)) ∧
      PairLive f s v := by
  have second : Fits (4 + offsets f.width n + offsets f.width n) :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ b) size
  have first : Fits (4 + offsets f.width n) :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) second
  let part := f.col k n b none
  let next := f.col k n b (some s.mem.nextAllocId)
  let ⟨u,left,h⟩ := part.run fresh below count first
  let ⟨v,right,g⟩ := next.run (nextFresh s f fresh h) ((Progress.stable h).below below)
    count second
  have eq : u.mem.nextAllocId = s.mem.nextAllocId + 1 := by rw [h.mem]; rfl
  rw [eq] at right
  refine ⟨v,?_,pair_live fresh h g⟩
  exact (f.start k s n b).thenDo (left.thenDo ((f.between k u n b _ _).thenDo
    (right.thenDo (f.finish_bytes k v n _ _ size))))

end Frame
end Removals.Plan
