-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PlanSlot
public import WidthRead
public import LeafSection

@[expose] public section

namespace Removals.Plan

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState

open Anneal.MirSymExec.V2.ProgramExec
open Search (Grows)
open Search.U64 (Safe Progress Advance)

namespace Frame

open Search (noneOp noneArg)

variable {s v : StateTb} {t : TbTagVal}

theorem slot_memory (f : Frame) (fresh : Fresh s.mem) :
    execCoreCallOpWithMemOutcome (f.save s).mem noneOp
      (noneArg (addressOf s.mem.nextAllocId)) .bool =
        .ok (.bool f.width.isNone) (f.save s).mem :=
  f.widthSlot.slot_memory fresh

theorem slot_read (f : Frame) (fresh : Fresh s.mem) (mem : v.mem = (f.save s).mem)
    (shared : Shared v widthTy (addr s.mem.nextAllocId) t) :
    ∃ u, tbReadIntegerBytes v (addressOf s.mem.nextAllocId) t 8 = .ok u ∧ Stable v u :=
  f.widthSlot.slot_read fresh mem shared

theorem slot_core (f : Frame) (fresh : Fresh s.mem) (mem : v.mem = (f.save s).mem)
    (shared : Shared v widthTy (addr s.mem.nextAllocId) t)
    (below : Below v.nextFrameId v.tbState.frames) (dst : Nat) :
    ∃ u : StateTb, execCoreCallTb {} dst {} v noneOp (noneArg (addressOf s.mem.nextAllocId))
      [t] .bool [] = (.ok (.bool f.width.isNone) u.mem,.none,u) ∧ Stable v u :=
  f.widthSlot.slot_core fresh mem shared below dst

end Frame
end Removals.Plan
