-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PlanSlots
public import RetCount

@[expose] public section

namespace Removals.Plan

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState

open Anneal.MirSymExec.V2.ProgramExec
open Search (Grows)
open Search.U64 (Safe Progress Advance)

open Frame
open Search (Fits)
namespace Column

variable {s : StateTb} {x : Nat}

theorem fixed (c : Column) (v : StateTb) (x firstId : Nat) :
    Steps c.f.prog (c.checked v x firstId false) (c.ending v x firstId) := by
  cases c with
  | mk _ _ _ _ p =>
    cases p <;> exact Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.one rfl)))

abbrev withSize (c : Column) (v : StateTb) (x firstId : Nat) :=
  c.k.atPc v 13 (c.block 3) 0
    (c.ls x (resident firstId) [Search.unit,unset,dead,unset,word c.n,word 4,unset,unset]) (c.ts .none .none)

theorem copy_count (c : Column) (v : StateTb) (x firstId : Nat) (count : Fits c.n) :
    Steps c.f.prog (c.checked v x firstId true) (c.withSize v x firstId) := by
  cases c with
  | mk _ _ _ _ p =>
    cases p <;> (
      refine Steps.move rfl ?_
      refine Steps.move rfl ?_
      refine Steps.move rfl ?_
      refine Steps.move rfl ?_
      refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl count.valid rfl rfl rfl rfl) ?_
      refine Steps.move rfl ?_
      exact Steps.one rfl)

/-- The MIR multiplies count by sizeof(u32). The decoder model uses
the opposite factor order. Both overflow flags are false. -/
theorem add_offsets (c : Column) (v : StateTb) (firstId : Nat) (count : Fits c.n)
    (stop : Fits (x + 4 * c.n)) :
    Steps c.f.prog (c.withSize v x firstId) (c.ending v (x + 4 * c.n) firstId) := by
  rw [Nat.mul_comm 4] at stop
  rw [Nat.mul_comm 4]
  have start : Fits x := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) stop
  have prod : Fits (c.n * 4) := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) stop
  have mul := Fits.mul count (show Fits 4 from by unfold Fits; decide) prod
  have add := Fits.add start prod stop
  let pos (bb pc z : Nat) (size factor scale p q : LocalSlot) :=
    c.k.atPc v 13 (c.block bb) pc
      (c.ls z (resident firstId) [Search.unit,unset,dead,size,factor,scale,p,q])
      (c.ts .none .none)
  let y := c.n * 4
  let z := x + y
  -- Name the intermediate frames. Each assertion consumes the flag
  -- and leaves a partially moved tuple until its word is read.
  cases c with
  | mk _ _ n _ p =>
    cases p <;> (
      refine Steps.move (t := pos 3 1 x unset (word n) (word 4) (live (okVal y)) unset) ?_ ?_
      · exact assignAt rfl rfl rfl rfl rfl rfl
          (Search.sizeOp (.inl rfl) rfl rfl mul) prod.pair rfl rfl rfl rfl
      refine Steps.move (t := pos 4 0 x unset (word n) (word 4) (pendingPair y) unset) rfl ?_
      refine Steps.move (t := pos 4 1 x (word y) (word n) (word 4) unset unset) ?_ ?_
      · exact assignAt rfl rfl rfl rfl rfl rfl rfl prod.valid rfl rfl rfl rfl
      refine Steps.move (t := pos 4 2 x (word y) (word n) dead unset unset) rfl ?_
      refine Steps.move (t := pos 4 3 x (word y) dead dead unset unset) rfl ?_
      refine Steps.move (t := pos 4 4 x (word y) dead dead unset (live (okVal z))) ?_ ?_
      · exact assignAt rfl rfl rfl rfl rfl rfl
          (Search.binary (.inr rfl) rfl rfl add) stop.pair rfl rfl rfl rfl
      refine Steps.move (t := pos 5 0 x (word y) dead dead unset (pendingPair z)) rfl ?_
      refine Steps.move (t := pos 5 1 z (word y) dead dead unset unset) ?_ ?_
      · exact assignAt rfl rfl rfl rfl rfl rfl rfl stop.valid rfl rfl rfl rfl
      refine Steps.move (t := pos 5 2 z dead dead dead unset unset) rfl ?_
      refine Steps.move (t := pos 5 3 z dead dead dead unset unset) rfl ?_
      exact Steps.one rfl)

theorem run (c : Column) (fresh : Fresh s.mem) (older : Below s.nextFrameId s.tbState.frames)
    (count : Fits c.n) (stop : Fits (x + offsets c.f.width c.n)) :
    ∃ u, Steps c.f.prog (c.beginRead s x)
      (c.ending u (x + offsets c.f.width c.n) s.mem.nextAllocId) ∧ Stable (c.f.save s) u := by
  let ⟨v,run,keep⟩ := c.test x fresh older
  refine ⟨v,Steps.thenDo run ?_,keep⟩
  cases h : c.f.width with
  | some _ => exact c.fixed _ _ _
  | none =>
    rw [h] at stop
    exact Steps.thenDo (c.copy_count _ _ _ count) (c.add_offsets _ _ count stop)

end Column
end Removals.Plan
