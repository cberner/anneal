-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PlanSlotRead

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


/-- The two offset-table computations share one proof. The second
must keep the first promoted option alive until the callee returns. -/
structure Column where
  f : Frame
  k : Link
  n : Nat
  b : Nat
  prior : Option Nat

namespace Column

abbrev values (c : Column) := c.prior.isSome
abbrev block (c : Column) (i : Nat) := Search.phaseBlock c.values i
abbrev slot (c : Column) (i : Nat) := Search.phaseLocal c.values i
abbrev src (c : Column) := if c.values then 4 else 3

abbrev ls (c : Column) (x : Nat) (widthSlot : LocalSlot) (row : List LocalSlot) :=
  [unset,word c.n,word c.b] ++
    (match c.prior with
    | none => [widthSlot,live c.f.widthVal]
    | some keySlot => [resident keySlot,widthSlot]) ++
    [word x] ++
    (if c.values then Search.emptyPhase ++ row else row ++ Search.emptyPhase) ++ [dead,unset]

abbrev ts (c : Column) (widthTag refTag : TbTagVal) :=
  [TbTagVal.none,.none,.none] ++
    (if c.values then [.none,widthTag] else [widthTag,c.f.widthTag]) ++
    (if c.values then List.replicate 11 .none ++ [refTag] ++ List.replicate 7 .none
     else List.replicate 3 .none ++ [refTag] ++ List.replicate 15 .none)

abbrev row (slot : LocalSlot) := [Search.unit,unset,slot,dead,dead,dead,unset,unset]

abbrev beginRead (c : Column) (s : StateTb) (x : Nat) :=
  c.k.atPc s 13 (c.block 0) 5
    (c.ls x (live c.f.widthVal) (row unset)) (c.ts c.f.widthTag .none)

abbrev held (c : Column) (x keySlot : Nat) := c.ls x (resident keySlot) (row unset)

abbrev borrowed (c : Column) (s : StateTb) (x keySlot : Nat) (t : TbTagVal) :=
  c.k.atPc s 13 (c.block 0) 6
    (c.ls x (resident keySlot) (row (live (addr keySlot)))) (c.ts .none t)

abbrev checked (c : Column) (s : StateTb) (x keySlot : Nat) (absent : Bool) :=
  c.k.atPc s 13 (c.block 1) 0
    (c.ls x (resident keySlot) [Search.unit,flag absent,unset,dead,dead,dead,unset,unset]) (c.ts .none .none)

abbrev ending (c : Column) (s : StateTb) (x keySlot : Nat) :=
  c.k.atPc s 13 (c.block 7) 0
    (c.ls x (resident keySlot) [Search.unit,unset,dead,dead,dead,dead,unset,unset]) (c.ts .none .none)

variable {s : StateTb}

theorem borrow (c : Column) (x : Nat) (fresh : Fresh s.mem) :
    ∃ u t, Steps c.f.prog (c.beginRead s x) (c.borrowed u x s.mem.nextAllocId t) ∧
      Stable (c.f.save s) u ∧ Shared u widthTy (addr s.mem.nextAllocId) t := by
  let st := c.beginRead s x
  have same : Stable (c.f.save s) (c.f.save st) := overlay _ _
  let ⟨u,t,run,keep,ref⟩ := c.f.promote_ref (s := st) (dst := c.slot 8)
    (src := c.src) (ls := c.ls x (live c.f.widthVal) (row unset))
    (ts := c.ts c.f.widthTag .none) (ls' := c.held x s.mem.nextAllocId)
    (ts' := c.ts .none .none) fresh
    (by cases c with | mk _ _ _ _ p => cases p <;> rfl)
    (by cases c with | mk _ _ _ _ p => cases p <;> rfl)
    (by cases c with | mk _ _ _ _ p => cases p <;> rfl)
    (by cases c with | mk _ _ _ _ p => cases p <;> rfl)
    (by cases c with | mk _ _ _ _ p => cases p <;> rfl)
  refine ⟨u,t,Steps.one ?_,same.trans keep,ref⟩
  cases c with
  | mk _ _ _ _ p =>
    cases p <;> exact statement (body := body_13) rfl rfl rfl rfl
      (assign (s' := u) rfl rfl run (write_local rfl rfl rfl rfl) rfl)

theorem test (c : Column) (x : Nat) (fresh : Fresh s.mem)
    (below : Below s.nextFrameId s.tbState.frames) :
    ∃ u, Steps c.f.prog (c.beginRead s x)
      (c.checked u x s.mem.nextAllocId c.f.width.isNone) ∧ Stable (c.f.save s) u := by
  let ⟨v,t,run,keep,loan⟩ := c.borrow x fresh
  let st := c.borrowed v x s.mem.nextAllocId t
  have same : Stable v st := overlay _ _
  let whole := keep.trans same
  let ⟨u,tested,after⟩ := c.f.slot_core fresh whole.mem (loan.keep same.toPreserve)
    ((Progress.stable whole).below below) (c.slot 7)
  refine ⟨u,Steps.thenDo run (.one ?_),whole.trans after⟩
  cases c with
  | mk _ _ _ _ p =>
    cases p <;> exact eval_core (s'' := u) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl tested (write_at rfl rfl rfl rfl rfl)

end Column
end Removals.Plan
