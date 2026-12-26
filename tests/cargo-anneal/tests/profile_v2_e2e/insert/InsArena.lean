-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import LeafGrow
public import Anneal.MirSymExec.V2.Program.Reclaim

@[expose] public section

namespace Insert

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


open Anneal.MirSymExec.V2.ProgramExec

structure Pad where
  lay : LayoutData
  bs : List AllocByte

def layDown (m : MemoryState) : List Pad → MemoryState
  | [] => m
  | x :: xs => layDown (extend m x.lay x.bs true) xs

theorem freeAbove {m : MemoryState} {n : Nat} (fresh : Fresh m) (above : m.nextAllocId ≤ n) :
    findAllocation n m.allocations = none := by
  cases eq : findAllocation n m.allocations with
  | none => rfl
  | some a =>
    have lt := fresh a (findAllocation_mem eq)
    rw [allocation_id eq] at lt
    exact False.elim (Nat.not_lt_of_ge above lt)

theorem unused {m : MemoryState} (fresh : Fresh m) :
    findAllocation m.nextAllocId m.allocations = none := freeAbove fresh (Nat.le_refl _)

namespace Pad

variable {m : MemoryState} {x : Pad} {xs : List Pad}

private def additions (id : Nat) : List Pad → List Allocation
  | [] => []
  | b :: bs => ⟨id,b.lay.alignLog2,.mut,b.bs,true⟩ :: additions (id + 1) bs

private theorem layout (m : MemoryState) (xs : List Pad) :
    layDown m xs = ⟨m.nextAllocId + xs.length, m.allocations ++ additions m.nextAllocId xs,
      m.exposedAllocs⟩ := by
  induction xs generalizing m with
  | nil =>
    rw [layDown,additions,List.append_nil]
    rfl
  | cons x xs ih =>
    rw [layDown,ih]
    unfold extend
    dsimp only
    rw [List.length_cons,Nat.add_assoc,Nat.add_comm 1,List.append_assoc]
    rfl

theorem snoc (m : MemoryState) (xs : List Pad) (x : Pad) :
    layDown m (xs ++ [x]) = extend (layDown m xs) x.lay x.bs true := by
  induction xs generalizing m with
  | nil => rfl
  | cons y ys ih => exact ih (extend m y.lay y.bs true)

theorem next (m : MemoryState) (xs : List Pad) :
    (layDown m xs).nextAllocId = m.nextAllocId + xs.length := by
  rw [layout]

theorem fresh (hm : Fresh m) (xs : List Pad) : Fresh (layDown m xs) := by
  induction xs generalizing m with
  | nil => exact hm
  | cons y ys ih => exact ih (fresh_extend hm y.lay y.bs true)

theorem first (hm : Fresh m) (x : Pad) (xs : List Pad) :
    findAllocation m.nextAllocId (layDown m (x :: xs)).allocations =
      some (stackAlloc m x.lay x.bs true) := by
  rw [layout]
  change findAllocation m.nextAllocId (m.allocations ++ (stackAlloc m x.lay x.bs true ::
    additions (m.nextAllocId + 1) xs)) = _
  rw [findAllocation_append_of_lt hm]
  rw [findAllocation,show (stackAlloc m x.lay x.bs true).allocId = m.nextAllocId from rfl,
    Nat.beq_refl]
  rfl

theorem retireFirst (hm : Fresh m) (x : Pad) (xs : List Pad) :
    let mem := layDown m (x :: xs)
    {mem with allocations := replaceAllocation (stackAlloc m x.lay x.bs false) mem.allocations} =
      layDown (extend m x.lay x.bs false) xs := by
  dsimp only
  rw [layout,layout]
  unfold extend
  dsimp only
  rw [List.length_cons,Nat.add_assoc,Nat.add_comm 1,List.append_assoc,
    replaceAllocation_append_of_lt (a' := stackAlloc m x.lay x.bs false) hm]
  rw [additions,replaceAllocation_cons_eq (show Nat.beq _
    (stackAlloc m x.lay x.bs false).allocId = true from nat_beq_refl m.nextAllocId)]
  rfl

end Pad
end Insert
