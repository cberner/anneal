-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsColumn

@[expose] public section

namespace Insert.Column

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


open Anneal.MirSymExec.V2.ProgramExec
open Search.Spill (Slot)
variable {s : StateTb}

theorem prepare (c : Column) (s : StateTb) (a : Nat) :
    Steps prog (c.prior s a) (c.testing s a) := by
  cases c with
  | mk f id free prev =>
    cases prev <;> exact Steps.move rfl (Steps.move rfl (Steps.one rfl))

theorem lend (c : Column) (ok : WidthsOk c.f.d.fmt) (a : Nat) (fresh : Fresh s.mem) :
    ∃ u t, Steps prog (c.testing s a) (c.borrowed u a s.mem.nextAllocId t) ∧
      Stable ((c.entry ok).save s) u ∧ Shared u widthTy (Inspect.addr s.mem.nextAllocId) t := by
  let st := c.testing s a
  let e := c.entry ok
  have eq : Stable (e.save s) (e.save st) := overlay _ _
  let ls := c.slots a (live (optWidth c.width)) [Search.unit,unset,unset,dead,unset]
  let placed := c.slots a (Inspect.slot s.mem.nextAllocId) [Search.unit,unset,unset,dead,unset]
  let ⟨u,t,run,keep,ref⟩ := e.promote_ref (s := st) (dst := c.dst) (src := c.src)
    (tys := body_2.locals) (ls := ls) (ls' := placed) (ts := c.tags (label c.width) .none)
    (ts' := c.tags .none .none) fresh
    (by cases c with | mk _ _ _ p => cases p <;> rfl)
    (by cases c with | mk _ _ _ p => cases p <;> rfl)
    (by cases c with | mk _ _ _ p => cases p <;> rfl)
    (by cases c with | mk _ _ _ p => cases p <;> rfl)
    (by cases c with | mk _ _ _ p => cases p <;> rfl)
  refine ⟨u,t,Steps.one ?_,eq.trans keep,ref⟩
  cases c with
  | mk _ _ _ p =>
    cases p <;> exact statement (body := body_2) rfl rfl rfl rfl
      (assign (s' := u) rfl rfl run (write_local rfl rfl rfl rfl) rfl)

theorem test (c : Column) (ok : WidthsOk c.f.d.fmt) (a : Nat) (fresh : Fresh s.mem)
    (below : Below s.nextFrameId s.tbState.frames) :
    ∃ u, Steps prog (c.prior s a) (c.check u a s.mem.nextAllocId c.width.isNone) ∧
      Stable ((c.entry ok).save s) u := by
  let ⟨v,t,run,keep,loan⟩ := c.lend ok a fresh
  let st := c.borrowed v a s.mem.nextAllocId t
  have same : Stable v st := overlay _ _
  let whole := keep.trans same
  let ⟨u,tested,after⟩ := (c.entry ok).slot_core fresh whole.mem (loan.keep same.toPreserve)
    (Make.limitBelow whole below) c.tmp
  refine ⟨u,(c.prepare s a).thenDo (Steps.thenDo run (.one ?_)),whole.trans after⟩
  cases c with
  | mk _ _ _ p =>
    cases p <;> exact eval_core (s'' := u) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl tested (write_at rfl rfl rfl rfl rfl)

end Insert.Column
