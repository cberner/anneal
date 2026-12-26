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
public import Advance
public import WidthSlot
public import Anneal.MirSymExec.V2.Program.Borrow

@[expose] public section

namespace Removals.Plan

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState

open Anneal.MirSymExec.V2.ProgramExec
open Search (Grows)
open Search.U64 (Safe Progress Advance)

namespace Frame

abbrev layout : LayoutData := ⟨16,3⟩
abbrev widthRef := MirTy.ref .shared widthTy
abbrev resident (id : Nat) := LocalSlot.indirect ⟨id,0⟩
abbrev addressOf (id : Nat) : PtrVal := ⟨some id,0,.isize⟩
abbrev addr (id : Nat) := Val.ptr (addressOf id)
noncomputable abbrev encoded (f : Frame) := stored widthTy f.widthVal
noncomputable abbrev save (f : Frame) (s : StateTb) :=
  Promotion.packed s layout widthTy f.widthVal f.widthTag f.encoded

variable {s : StateTb} {m : MemoryState}

theorem readable (f : Frame) : Readable widthTy f.widthVal layout := by
  refine ⟨⟨rfl,rfl,f.encoded,?_,?_,?_⟩,rfl,rfl,rfl,rfl,?_⟩ <;>
    cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> first | rfl | exact fun _ _ => rfl

def widthSlot (f : Frame) : Search.Spill.Slot :=
  ⟨f.width,f.widthTag,f.readable,by
    cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> rfl⟩

theorem unused (fresh : Fresh m) : findAllocation m.nextAllocId m.allocations = none :=
  Search.Spill.Slot.unused fresh

theorem placed (f : Frame) (fresh : Fresh s.mem) :
    findAllocation s.mem.nextAllocId (f.save s).mem.allocations =
      some (stackAlloc s.mem layout f.encoded true) :=
  f.widthSlot.placed fresh

theorem growth (f : Frame) (fresh : Fresh s.mem) : Grows s (f.save s) :=
  f.widthSlot.growth fresh

theorem origin (f : Frame) (fresh : Fresh s.mem) :
    Rooted (f.save s) s.mem.nextAllocId s.nextTag :=
  f.widthSlot.origin fresh

theorem parent (f : Frame) (fresh : Fresh s.mem) :
    Shared (f.save s) widthTy (addr s.mem.nextAllocId) (.ptrTag (some s.nextTag)) :=
  f.widthSlot.parent fresh

theorem ref_valid (f : Frame) (fresh : Fresh s.mem) :
    refValidInMemTb (f.save s).mem .shared widthTy (addr s.mem.nextAllocId) {} none [] =
      .ok () :=
  f.widthSlot.ref_valid fresh

theorem promote_ref (f : Frame) (fresh : Fresh s.mem)
    {ls ls' : List LocalSlot} {ts ts' : List TbTagVal} {src dst : Nat}
    (typ : get body_13.locals src = some widthTy)
    (value : get ls src = some (live f.widthVal))
    (tag : get ts src = some f.widthTag)
    (slots : set ls src (resident s.mem.nextAllocId) = some ls')
    (tags : set ts src .none = some ts') :
    ∃ u t, evalRvalueTb {} (some dst) body_13.locals ls ts s widthRef
      (.ref .shared (localPlace src)) body_13.vtables =
        .ok (addr s.mem.nextAllocId,t,ls',ts',u) ∧
      Stable (f.save s) u ∧ Shared u widthTy (addr s.mem.nextAllocId) t :=
  f.widthSlot.promote_ref fresh typ value tag slots tags

end Frame
end Removals.Plan
