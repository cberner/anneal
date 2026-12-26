-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SeparatorWrapper

namespace Separator.Entry

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.ReadState Anneal.MirWp.Borrowed
open Search Search.U64

variable {e : Entry} {s u : StateTb} {xs ys : List UInt8} {l r : TbTagVal}

open Anneal.MirSymExec.V2.ProgramExec (Fresh stored)
open Search.Spill Search.Spill.Slot

def slot : Slot :=
  ⟨none, .none, by
    refine ⟨⟨rfl, rfl, stored widthTy (optWidth none), rfl, rfl, rfl⟩,
      rfl, rfl, rfl, rfl, ?_⟩
    exact fun _ _ => rfl, rfl⟩

theorem absent (fresh : Fresh s.mem) :
    execCoreCallOpWithMemOutcome (slot.save s).mem (.optionIsSome uint)
      (noneArg (addressOf s.mem.nextAllocId)) .bool = .ok (.bool false) (slot.save s).mem := by
  let m := (slot.save s).mem
  change CoreCallOutcome.ofExcept
    (match loadOptionRefV2 m .shared uint (addressOf s.mem.nextAllocId) with
      | .error k => Except.error k
      | .ok x => .ok (Val.bool x.isSome, m)) = _
  rw [slot.load fresh]
  rfl

theorem test (fresh : Fresh s.mem) (keep : Stable (slot.save s) u)
    (shared : Shared u widthTy (addr s.mem.nextAllocId) l)
    (below : Below s.nextFrameId s.tbState.frames) :
    ∃ z : StateTb, execCoreCallTb {} 12 {} u (.optionIsSome uint)
      (noneArg (addressOf s.mem.nextAllocId)) [l] .bool [] =
        (.ok (.bool false) z.mem, .none, z) ∧ Stable u z := by
  let ⟨x, b, enter, pres, top, live⟩ := transient shared ((Progress.stable keep).below below)
  let ⟨z, rd, after⟩ := slot.slot_read fresh (pres.mem.trans keep.mem) live
  have op := absent fresh
  rw [← after.mem.trans (pres.mem.trans keep.mem)] at op
  let ⟨out, finish, stable, _⟩ := endTransient (pres.trans after.toPreserve)
    (after.top top) (.bool false) .none
  refine ⟨out, ?_, stable⟩
  dsimp only [execCoreCallTb, noneArg, widthRef]
  rw [enter]
  dsimp only
  change tbEndTransientSliceCall u.nextFrameId
    (match tbReadIntegerBytes x (addressOf s.mem.nextAllocId) b 8 with
     | .error k => (.fault k, .none, x)
     | .ok st =>
       match execCoreCallOpWithMemOutcome st.mem (.optionIsSome uint)
           (noneArg (addressOf s.mem.nextAllocId)) .bool with
       | .fault k => (.fault k, .none, st)
       | .panicked => (.panicked, .none, st)
       | .ok val m => (.ok val m, .none, {st with mem := m})) = _
  rw [rd]
  dsimp only
  rw [op]
  exact finish

end Separator.Entry
