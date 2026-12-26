-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PlanCalls

@[expose] public section

namespace Removals.Plan

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState

namespace Frame

abbrev branchSlots (f : Frame) (n b : Nat) (test : LocalSlot) :=
  f.slots unset (word n) (word b) dead dead dead unset unset test dead dead dead dead dead
    dead dead dead dead unset

abbrev branch (f : Frame) (s : StateTb) (block n b : Nat) :=
  f.k.atPc s f.id block 0 (f.branchSlots n b unset) f.noTags

abbrev firstSlots (f : Frame) (n b : Nat) (key value : LocalSlot) :=
  f.preparing n b key value dead dead unset

abbrev withKey (f : Frame) :=
  f.tags .none .none .none f.widthTag .none .none .none

abbrev keyCall (f : Frame) (s : StateTb) (n b : Nat) :=
  f.k.atPc s f.id 3 7 (f.firstSlots n b unset dead) f.noTags

abbrev keyResult (f : Frame) (s : StateTb) (n b : Nat) :=
  f.k.atPc s f.id 4 0 (f.firstSlots n b (live f.widthVal) dead) f.withKey

abbrev valueCall (f : Frame) (s : StateTb) (n b : Nat) :=
  f.k.atPc s f.id 4 1 (f.firstSlots n b (live f.widthVal) unset) f.withKey

/-- Set up the call operands on the nonempty branch. -/
private theorem prepare (f : Frame) (s : StateTb) {n b : Nat}
    (hn : n < Retained.limit) (hb : b < Retained.limit) :
    Steps f.prog (f.branch s 3 n b) (f.keyCall s n b) := by
  let pc := fun i m x y =>
    f.k.atPc s f.id 3 i (f.slots unset (word n) (word b) dead dead dead unset unset dead
      m x y dead dead dead dead dead dead unset) f.noTags
  have a : Steps f.prog (f.branch s 3 n b) (pc 3 unset unset dead) := by
    cases f with
    | mk kind _ _ _ _ _ _ _ _ =>
      cases kind <;> exact Steps.move rfl (Steps.move rfl (.one rfl))
  have c : Steps f.prog (pc 4 unset (word n) dead) (pc 5 unset (word n) unset) := by
    cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> exact .one rfl
  have d : Steps f.prog (pc 6 unset (word n) (word b)) (f.keyCall s n b) := by
    cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> exact .one rfl
  refine a.thenDo (Steps.move ?_ (c.thenDo (Steps.move ?_ d)))
  · cases f with
    | mk kind _ _ _ _ _ _ _ _ =>
      cases kind <;> exact assignAt rfl rfl rfl rfl rfl rfl rfl (valid hn) rfl rfl rfl rfl
  · cases f with
    | mk kind _ _ _ _ _ _ _ _ =>
      cases kind <;> exact assignAt rfl rfl rfl rfl rfl rfl rfl (valid hb) rfl rfl rfl rfl

theorem widths (f : Frame) {s : StateTb} {n b : Nat}
    (below : Below s.nextFrameId s.tbState.frames)
    (hn : n < Retained.limit) (hb : b < Retained.limit) :
    ∃ z, Steps f.prog (f.branch s 3 n b) (f.atService z n b) ∧ Stable s z := by
  let x := f.keyCall s n b
  have first : ∃ u, Steps f.prog x (f.keyResult u n b) ∧ Stable x u := by
    refine f.readWidth (b := 3) (pc := 7) (dst := 15) (ls := f.firstSlots n b unset dead)
      (ts := f.noTags) below ?_ ?_ rfl rfl rfl ?_
    · cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> rfl
    · intro u
      cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> rfl
    · cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> rfl
  let ⟨u,start,before⟩ := first
  have before' : Stable s u := (overlay s _).trans before
  have next : Steps f.prog (f.keyResult u n b) (f.valueCall u n b) := by
    cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> exact .one rfl
  let y := f.valueCall u n b
  have fresh : Below y.nextFrameId y.tbState.frames := by
    change Below u.nextFrameId u.tbState.frames
    rw [before'.frames]
    exact fun frame h => Nat.lt_of_lt_of_le (below frame h) before'.next
  have second : ∃ z, Steps f.prog y (f.atService z n b) ∧ Stable y z := by
    refine f.readWidth (b := 4) (pc := 1) (dst := 16)
      (ls := f.firstSlots n b (live f.widthVal) unset) (ts := f.withKey) fresh
      ?_ ?_ rfl rfl rfl ?_
    · cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> rfl
    · intro v
      cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> rfl
    · cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> rfl
  let ⟨z,last,after⟩ := second
  exact ⟨z,(f.prepare s hn hb).thenDo (start.thenDo (next.thenDo last)),
    before'.trans ((overlay u _).trans after)⟩

end Frame
end Removals.Plan
