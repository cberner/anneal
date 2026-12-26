-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import LeafSection
public import LeafGrow
public import Anneal.MirSymExec.V2.Program.Borrow
public import Anneal.MirWp.TbTransient

@[expose] public section

namespace Search.Spill

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


open Anneal.MirSymExec.V2.ProgramExec

abbrev layout : LayoutData := ⟨16,3⟩

/-- Both the planner and the insertion check borrow an immediate
Option<usize>. The emitted bytes re-decode and the test reads a plain
integer discriminant, including for None with an uninitialized payload. -/
structure Slot where
  width : Option Nat
  widthTag : TbTagVal
  readable : Readable widthTy (optWidth width) layout
  plain : tbBytesHaveNoProv ((stored widthTy (optWidth width)).take 8) = true

namespace Slot
abbrev widthVal (f : Slot) := optWidth f.width
abbrev resident (id : Nat) := LocalSlot.indirect ⟨id,0⟩
abbrev addressOf (id : Nat) : PtrVal := ⟨some id,0,.isize⟩
abbrev addr (id : Nat) := Val.ptr (addressOf id)
noncomputable abbrev encoded (f : Slot) := stored widthTy f.widthVal
noncomputable abbrev save (f : Slot) (s : StateTb) :=
  Promotion.packed s layout widthTy f.widthVal f.widthTag f.encoded

variable {s : StateTb} {m : MemoryState}

theorem unused (fresh : Fresh m) : findAllocation m.nextAllocId m.allocations = none := by
  cases eq : findAllocation m.nextAllocId m.allocations with
  | none => rfl
  | some a =>
    have lt := fresh a (findAllocation_mem eq)
    rw [allocation_id eq] at lt
    exact False.elim (Nat.lt_irrefl _ lt)

theorem placed (f : Slot) (fresh : Fresh s.mem) :
    findAllocation s.mem.nextAllocId (f.save s).mem.allocations =
      some (stackAlloc s.mem layout f.encoded true) := find_extend fresh layout f.encoded true

theorem growth (f : Slot) (fresh : Fresh s.mem) : Grows s (f.save s) := by
  refine Grows.pack (unused fresh) ?_
  intro id off h tags
  unfold widthVal
  cases f.width <;> cases f.widthTag <;> rfl

theorem origin (f : Slot) (fresh : Fresh s.mem) :
    Rooted (f.save s) s.mem.nextAllocId s.nextTag :=
  packed_root (unused fresh) f.readable.1.bytes.2.1

theorem parent (f : Slot) (fresh : Fresh s.mem) :
    Shared (f.save s) widthTy (addr s.mem.nextAllocId) (.ptrTag (some s.nextTag)) := by
  refine .ptr (n := 16) rfl (.backed rfl rfl (f.origin fresh).tag (f.placed fresh) ?_)
  change 16 ≤ f.encoded.length
  exact Nat.le_of_eq f.readable.1.bytes.2.1.symm

theorem ref_valid (f : Slot) (fresh : Fresh s.mem) :
    refValidInMemTb (f.save s).mem .shared widthTy (addr s.mem.nextAllocId) {} none [] =
      .ok () :=
  valid_spill fresh f.readable

/-- Borrow a width argument of either method, after promoting it to a
fresh slot. Leave the caller's allocations available for the next loan. -/
theorem promote_ref (f : Slot) (fresh : Fresh s.mem)
    {tys : List MirTy} {ls ls' : List LocalSlot} {ts ts' : List TbTagVal} {src dst : Nat}
    (typ : Borrowed.get tys src = some widthTy)
    (value : Borrowed.get ls src = some (live f.widthVal))
    (tag : Borrowed.get ts src = some f.widthTag)
    (slots : Borrowed.set ls src (resident s.mem.nextAllocId) = some ls')
    (tags : Borrowed.set ts src .none = some ts') :
    ∃ u t, evalRvalueTb {} (some dst) tys ls ts s widthRef
      (.ref .shared (localPlace src)) [] =
        .ok (addr s.mem.nextAllocId,t,ls',ts',u) ∧
      Stable (f.save s) u ∧ Shared u widthTy (addr s.mem.nextAllocId) t := by
  let ⟨u,t,step,stay,shared⟩ := (f.parent fresh).share
  let ⟨enc,size,_⟩ := f.readable.1.bytes
  have placed := Promotion.promote (s := s) (unused fresh) (lay := layout) rfl enc size
    (Nat.zero_lt_succ 15) typ value tag slots tags
  refine ⟨u,t,?_,stay,shared⟩
  change evalRefRvalueTb {} dst tys ls ts s widthRef .shared (localPlace src) [] = _
  dsimp only [evalRefRvalueTb,localPlace]
  rw [placed]
  let v := f.save s
  let rv := addr s.mem.nextAllocId
  change (match refValidInMemTb v.mem .shared widthTy rv {} none [] with
    | .error k => Except.error k
    | .ok () => match tbReborrowVal v none .default_ false widthRef rv
        (.ptrTag (tbLookupRootTag s.mem.nextAllocId v.allocRootTags)) {} none [] [] with
      | .error k => .error k
      | .ok (st,t') => .ok (rv,t',ls',ts',st)) = _
  rw [f.ref_valid fresh,(f.origin fresh).root,step]

end Slot
end Search.Spill
