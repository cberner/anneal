-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SeparatorStart

namespace Separator.Method

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.ReadState Anneal.MirWp.Borrowed
open Search Search.U64

variable {m : Method} {s u : StateTb} {xs ys : List UInt8} {l r : TbTagVal}

abbrev zipOut (m : Method) (s : StateTb) (l r : TbTagVal) (i : Nat)
    (it arg env : LocalSlot) (t : TbTagVal) :=
  m.k.atPc s 3 8 i (m.setup [unset, unset, unset, live m.zip, it, dead, arg, env])
    (m.tags 14 [.seq [l, r], .none, .none, .none, t])

theorem zipStep (h : m.Ready s xs ys) (a : m.a.At s l xs) :
    ∃ z r, Steps prog (m.zippedInput s l 2 unset .none)
      (m.zipOut z l r 0 unset unset dead .none) ∧ Stable s z ∧ m.b.At z r ys := by
  let st := m.zippedInput s l 2 unset .none
  have view : Stable s st := overlay _ _
  let ⟨u, t, step, keep, b⟩ := use_slice (tys := ByteMir.body_3.locals)
    (ls := m.setup [unset, unset, unset, unset, live m.iter, dead, unset])
    (ts := m.tags 15 [.seq [l], .none, .none]) (op := .copy ⟨2, []⟩)
    (h.right.view.keep view.toPreserve) 17 rfl
  let q := m.zippedInput u l 3 (live m.b.val) t
  have copy : Steps prog st q :=
    Steps.one (statement (body := ByteMir.body_3) rfl rfl rfl rfl
      (assign (s' := u) rfl rfl step (write_local b.check rfl rfl rfl) rfl))
  have next : Stable u q := overlay _ _
  have before := (view.trans keep).trans next
  have ready := h.keep before
  let ⟨z, r, call, after, loan⟩ := m.zipCall l
    (ready.right.retag (.refl _) (b.live.keep next.toPreserve)) ready.below
  have fit : checkValV2 m.zip ByteMir.ty_5 = true := by
    change (checkValV2 m.a.val slice && (checkValV2 m.b.val slice && true)) = true
    rw [a.view.check, b.check]
    rfl
  refine ⟨z, r, copy.thenDo (Steps.one ?_), before.trans after, loan⟩
  exact eval_core (s' := q) (s'' := z) (d := 14)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl call (write_at fit rfl rfl rfl rfl)

abbrev countAt (m : Method) (s : StateTb) (l r : TbTagVal) (i : Nat)
    (it env : LocalSlot) :=
  m.k.atPc s 3 9 i (m.setup [unset, unset, live m.takeWhile, it, dead, dead, dead, env])
    (m.tags 13 [.seq [l, r, .none]])

theorem package (a : m.a.At s l xs) (b : m.b.At s r ys) :
    Steps prog (m.zipOut s l r 0 unset unset dead .none) (m.countAt s l r 2 dead dead) := by
  refine Steps.move (t := m.zipOut s l r 1 unset dead dead .none) rfl ?_
  refine Steps.move (t := m.zipOut s l r 2 dead dead dead .none) rfl ?_
  refine Steps.move (t := m.zipOut s l r 3 dead dead unset .none) rfl ?_
  let q := m.zipOut s l r 4 dead dead (live (.tuple [])) (.seq [])
  refine Steps.move (t := q) rfl ?_
  have fit : checkValV2 m.takeWhile ByteMir.ty_4 = true := by
    change (checkValV2 m.a.val slice && (checkValV2 m.b.val slice && true)) = true
    rw [a.view.check, b.view.check]
    rfl
  refine Steps.move (t := m.countAt s l r 0 unset unset) ?_ ?_
  · exact eval_core (s' := q) (s'' := q) (d := 13)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (write_at fit rfl rfl rfl rfl)
  exact Steps.move (t := m.countAt s l r 1 unset dead) rfl (Steps.one rfl)

end Separator.Method
