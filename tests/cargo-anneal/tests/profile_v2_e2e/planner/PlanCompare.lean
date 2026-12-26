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
public import Anneal.MirSymExec.V2.Program.Arithmetic

@[expose] public section

namespace Removals.Plan

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState

open Anneal.MirSymExec.V2.ProgramExec
open Search (Grows)
open Search.U64 (Safe Progress Advance)

namespace Frame

open Search (Fits)

variable {s : StateTb} {n b p : Nat}

theorem divide (hp : Fits p) :
    evalBinOp .div (usize p) (usize 3) = .ok (usize (Nat.div p 3)) := by
  have ht : Fits 3 := by unfold Fits; decide
  have div := div_unsigned hp.encoded ht.encoded (by decide)
  rw [hp.bits,ht.bits] at div
  have bound : Nat.div p 3 < intWidthModulus .isize :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hp
  unfold scalarResult at div
  rw [Nat.mod_eq_of_lt bound] at div
  exact div

theorem less (hn : Fits n) (hp : Fits p) :
    evalBinOp .lt (usize n) (usize p) = .ok (.bool (decide (n < p))) := by
  have test := lt_unsigned hn.encoded hp.encoded
  rw [hn.bits,hp.bits] at test
  exact test

theorem div_rvalue {d : Nat} {tys : List MirTy}
    {ls ls₁ ls₂ : List LocalSlot} {ts ts₁ ts₂ : List TbTagVal}
    {lhs rhs : Operand} {x y z : Val}
    (left : evalPrimitiveOperandTb tys ls ts s lhs = .ok (x,ls₁,ts₁,s))
    (right : evalPrimitiveOperandTb tys ls₁ ts₁ s rhs = .ok (y,ls₂,ts₂,s))
    (compute : evalBinOp .div x y = .ok z) :
    evalRvalueTb {} (some d) tys ls ts s Search.uint (.binaryOp .div lhs rhs) [] =
      .ok (z,.none,ls₂,ts₂,s) := by
  dsimp only [evalRvalueTb]
  rw [left]
  dsimp only
  rw [right]
  dsimp only
  rw [compute]

abbrev compareSlots (f : Frame) (n b p : Nat) (size page : LocalSlot) :=
  [unset,word n,word b,live f.widthVal,live f.widthVal,word p,word (f.occupancy n b),
    dead,dead,dead,dead,size,unset,page,unset]

abbrev compareAt (f : Frame) (k : Link) (s : StateTb) (n b p : Nat) :=
  k.atPc s 8 2 0 (f.compareSlots n b p (word (f.occupancy n b)) (word p)) f.emptyQuery

abbrev returnedSlots (f : Frame) (n b p : Nat) (merge : Bool) :=
  [flag merge,word n,word b,live f.widthVal,live f.widthVal,word p,
    dead,dead,dead,dead,dead,dead,dead,dead,unset]

abbrev queryExit (f : Frame) (k : Link) (s : StateTb) (n b p : Nat) (merge : Bool) :=
  k.atPc s 8 2 6 (f.returnedSlots n b p merge) f.emptyQuery

theorem div_guard (f : Frame) (k : Link) (s : StateTb)
    (hp : Fits p) (size : Fits (f.occupancy n b)) :
    Steps f.prog (f.queryReturn k s n b p) (f.compareAt k s n b p) := by
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl size.valid rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl hp.valid rfl rfl rfl rfl) ?_
  exact Steps.move rfl (Steps.one rfl)

theorem compare (f : Frame) (k : Link) (s : StateTb)
    (hp : Fits p) (size : Fits (f.occupancy n b)) :
    Steps f.prog (f.compareAt k s n b p)
      (f.queryExit k s n b p (decide (f.occupancy n b < Nat.div p 3))) := by
  have quotient : Fits (Nat.div p 3) := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hp
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (div_rvalue rfl rfl (divide hp)) quotient.valid rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (Search.binary (.inl rfl) rfl rfl (less size quotient)) rfl rfl rfl rfl rfl) ?_
  exact Steps.move rfl (Steps.move rfl (Steps.one rfl))

end Frame
end Removals.Plan
