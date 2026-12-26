-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import WidthSlot

@[expose] public section

namespace Search.Spill.Slot

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


open Anneal.MirSymExec.V2.ProgramExec

variable {s v : StateTb} {t : TbTagVal}

theorem load (f : Slot) (fresh : Fresh s.mem) :
    loadOptionRefV2 (f.save s).mem .shared uint (addressOf s.mem.nextAllocId) =
      .ok (f.width.map usize) := by
  let a := s.mem.nextAllocId
  let m := (f.save s).mem
  have valid : refValidInMem m .shared widthTy (addr a) = .ok () :=
    valid_spill fresh f.readable
  have read : loadIndirectV2 m widthTy ⟨a,0⟩ = .ok (some f.widthVal) :=
    load_fresh fresh f.readable.1
  change (match refValidInMem m .shared widthTy (addr a) with
    | .error k => Except.error k
    | .ok () => match loadIndirectV2 m widthTy ⟨a,0⟩ with
      | .error k => .error k
      | .ok (some (.optionVal x)) => .ok x
      | .ok _ => .error .undefined) = _
  rw [valid,read]

/-- The core read validates the option payload but its TB access is
just to the first eight bytes, containing the discriminant. -/
theorem slot_memory (f : Slot) (fresh : Fresh s.mem) :
    execCoreCallOpWithMemOutcome (f.save s).mem noneOp
      (noneArg (addressOf s.mem.nextAllocId)) .bool =
        .ok (.bool f.width.isNone) (f.save s).mem := by
  let a := s.mem.nextAllocId
  let m := (f.save s).mem
  change CoreCallOutcome.ofExcept (match loadOptionRefV2 m .shared uint (addressOf a) with
    | .error k => Except.error k
    | .ok x => .ok (Val.bool x.isNone, m)) = _
  rw [f.load fresh]
  cases f.width <;> rfl

theorem slot_read (f : Slot) (fresh : Fresh s.mem) (mem : v.mem = (f.save s).mem)
    (shared : Shared v widthTy (addr s.mem.nextAllocId) t) :
    ∃ u, tbReadIntegerBytes v (addressOf s.mem.nextAllocId) t 8 = .ok u ∧ Stable v u := by
  have range : Range v (addressOf s.mem.nextAllocId) t 16 := by
    cases shared with
    | ptr size live =>
      change some 16 = _ at size
      cases size
      exact live
  let ⟨u,rd,pres⟩ := range.read (width := 8) (start := 0)
    (Nat.add_le_add_left (by decide : 8 ≤ 16) 0)
  refine ⟨u,?_,pres⟩
  dsimp only [tbReadIntegerBytes]
  change tbAccessMem v (some s.mem.nextAllocId) (tbExtractPtrTag? t) (UInt64.toNat 0) 8
    .read = .ok u at rd
  rw [rd]
  change (match findAllocation s.mem.nextAllocId u.mem.allocations with
    | none => Except.error FaultKind.undefined
    | some b =>
      if tbBytesHaveNoProv ((b.bytes.drop 0).take 8) then .ok u else .error .unsupported) = _
  rw [pres.mem,mem,f.placed fresh]
  change (if tbBytesHaveNoProv (f.encoded.take 8) then Except.ok u
    else Except.error FaultKind.unsupported) = _
  exact ite_eq_left f.plain

theorem slot_core (f : Slot) (fresh : Fresh s.mem) (mem : v.mem = (f.save s).mem)
    (shared : Shared v widthTy (addr s.mem.nextAllocId) t)
    (below : Below v.nextFrameId v.tbState.frames) (dst : Nat) :
    ∃ u : StateTb, execCoreCallTb {} dst {} v noneOp (noneArg (addressOf s.mem.nextAllocId))
      [t] .bool [] = (.ok (.bool f.width.isNone) u.mem,.none,u) ∧ Stable v u := by
  let ⟨x,b,enter,pres,top,live⟩ := transient shared below
  let ⟨z,rd,keep⟩ := f.slot_read fresh (pres.mem.trans mem) live
  have op := f.slot_memory fresh
  rw [← keep.mem.trans (pres.mem.trans mem)] at op
  let ⟨out,finish,stable,_⟩ := endTransient (pres.trans keep.toPreserve)
    (keep.top top) (.bool f.width.isNone) .none
  refine ⟨out,?_,stable⟩
  dsimp only [execCoreCallTb,noneOp,noneArg,Search.widthRef]
  rw [enter]
  dsimp only
  change tbEndTransientSliceCall v.nextFrameId
    (match tbReadIntegerBytes x (addressOf s.mem.nextAllocId) b 8 with
     | .error k => (.fault k,.none,x)
     | .ok st =>
       match execCoreCallOpWithMemOutcome st.mem noneOp
           (noneArg (addressOf s.mem.nextAllocId)) .bool with
       | .fault k => (.fault k,.none,st)
       | .panicked => (.panicked,.none,st)
       | .ok val m => (.ok val m,.none,{st with mem := m})) = _
  rw [rd]
  dsimp only
  rw [op]
  exact finish

end Search.Spill.Slot
