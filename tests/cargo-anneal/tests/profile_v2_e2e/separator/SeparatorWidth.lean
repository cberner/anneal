-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SeparatorOption

namespace Separator.Entry

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.ReadState Anneal.MirWp.Borrowed
open Search Search.U64

variable {e : Entry} {s u : StateTb} {xs ys : List UInt8} {l r : TbTagVal}

open Anneal.MirSymExec.V2.ProgramExec (Fresh)
open Search.Spill Search.Spill.Slot

abbrev borrowed (e : Entry) (s : StateTb) (id : Nat) (t : TbTagVal) :=
  Caller.root.atPc s 0 8 1 (e.slots [unit, unset, live (addr id), resident id]) (e.tags 13 [t])

abbrev free (e : Entry) (s : StateTb) (id : Nat) :=
  Caller.root.atPc s 0 11 0 (e.slots [unit, unset, unset, resident id]) (e.tags 3 [])

abbrev released (e : Entry) (s : StateTb) :=
  Caller.root.atPc s 0 11 1 (e.slots [unit, unset, unset]) (e.tags 3 [])

theorem promote (e : Entry) (fresh : Fresh s.mem) :
    ∃ u t, Steps prog (e.result s) (e.borrowed u s.mem.nextAllocId t) ∧
      Stable (slot.save s) u ∧ Shared u widthTy (addr s.mem.nextAllocId) t := by
  let q := e.result s
  have same : Stable (slot.save s) (slot.save q) := overlay _ _
  let ⟨u, t, run, keep, ref⟩ := slot.promote_ref (s := q) (dst := 13) (src := 14)
    (tys := ByteMir.body_0.locals) (ls := e.slots [unit, unset, unset, live slot.widthVal])
    (ts := e.tags 3 []) (ls' := e.slots [unit, unset, unset, resident s.mem.nextAllocId])
    (ts' := e.tags 3 []) fresh rfl rfl rfl rfl rfl
  refine ⟨u, t, Steps.one ?_, same.trans keep, ref⟩
  exact statement (body := ByteMir.body_0) rfl rfl rfl rfl
    (assign (s' := u) rfl rfl run (write_local rfl rfl rfl rfl) rfl)

theorem inspect (e : Entry) (fresh : Fresh s.mem)
    (below : Below s.nextFrameId s.tbState.frames) :
    ∃ z, Steps prog (e.result s) (e.free z s.mem.nextAllocId) ∧ Stable (slot.save s) z := by
  let ⟨u, t, step, keep, loan⟩ := e.promote fresh
  let id := s.mem.nextAllocId
  let q := e.borrowed u id t
  have frame : Stable u q := overlay _ _
  let ⟨z, call, after⟩ := test fresh (keep.trans frame) (loan.keep frame.toPreserve) below
  let ls := e.slots [unit, flag false, unset, resident id]
  let post := Caller.root.atPc z 0 9 0 ls (e.tags 3 [])
  refine ⟨z, step.thenDo (Steps.move (t := post) ?_ (Steps.one rfl)),
    (keep.trans frame).trans after⟩
  exact eval_core (s' := q) (s'' := z) (d := 12)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl call (write_at rfl rfl rfl rfl rfl)

theorem route (h : e.Ready s xs ys) :
    ∃ z, Steps prog (first s e.a e.b e.t e.r) (e.released z) ∧ Progress s z := by
  let ⟨u, first, before⟩ := e.width h.below
  have ready := h.keep before
  have fresh := ready.safe.fresh
  let ⟨w, branch, keep⟩ := e.inspect fresh ready.below
  let q := e.free w u.mem.nextAllocId
  have frame : Stable w q := overlay _ _
  have saved : Saved u (slot.save u) layout slot.encoded :=
    .pack fresh rfl (slot.growth fresh)
  have stable := keep.trans frame
  let ⟨z, dead, after, eq⟩ := saved.pop (Scope.keep stable.toPreserve)
    (by rw [stable.frames]; exact ready.safe.clear _ (Nat.le_refl _))
  refine ⟨z, (first.thenDo branch).thenDo ?_,
    (Progress.stable before).trans ⟨after.advance, eq.trans stable.frames⟩⟩
  exact storageDead (j := 14) rfl rfl rfl rfl rfl rfl rfl rfl dead

end Separator.Entry
