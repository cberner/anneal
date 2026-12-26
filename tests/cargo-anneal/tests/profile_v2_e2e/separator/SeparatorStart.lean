-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SeparatorIterators

namespace Separator.Method

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.ReadState Anneal.MirWp.Borrowed
open Search Search.U64

variable {m : Method} {s u : StateTb} {xs ys : List UInt8} {l r : TbTagVal}

abbrev tags (m : Method) (i : Nat) (extra : List TbTagVal) :=
  [.none, m.t, m.r] ++ List.replicate (i - 3) .none ++ extra ++
    List.replicate (35 - i - extra.length) .none

abbrev initial (m : Method) := [unset, live m.a.val, live m.b.val]

abbrev head (m : Method) := m.initial ++ List.replicate 8 dead

abbrev tail := [unset] ++ List.replicate 15 dead

abbrev setup (m : Method) (slots : List LocalSlot) :=
  m.head ++ slots ++ List.replicate (8 - slots.length) dead ++ tail

abbrev start (m : Method) (s : StateTb) :=
  m.k.atPc s 3 0 0 (m.setup []) (m.tags 3 [])

abbrev iterArg (m : Method) (s : StateTb) (i : Nat) (v : LocalSlot) (t : TbTagVal) :=
  m.k.atPc s 3 6 i (m.setup [unset, unset, unset, unset, unset, v]) (m.tags 16 [t])

theorem prepare (m : Method) (s : StateTb) :
    Steps prog (m.start s) (m.iterArg s 8 unset .none) := by
  let boot (b i : Nat) (x y : LocalSlot) :=
    m.k.atPc s 3 b i (m.initial ++ [x, y] ++ List.replicate 14 dead ++ tail) (m.tags 3 [])
  let setupAt (i : Nat) :=
    m.k.atPc s 3 6 i (m.setup (List.replicate (i-2) unset)) (m.tags 3 [])
  refine Steps.move (t := boot 0 1 unit dead) rfl ?_
  refine Steps.move (t := boot 0 2 unit unset) rfl ?_
  refine Steps.move (t := boot 0 3 unit (flag false)) rfl ?_
  refine Steps.move (t := boot 5 0 unit unset) rfl ?_
  refine Steps.move (t := boot 5 1 unit unset) rfl ?_
  refine Steps.move (t := boot 6 0 unit unset) rfl ?_
  refine Steps.move (t := boot 6 1 unit dead) rfl ?_
  refine Steps.move (t := setupAt 2) rfl ?_
  refine Steps.move (t := setupAt 3) rfl ?_
  refine Steps.move (t := setupAt 4) rfl ?_
  refine Steps.move (t := setupAt 5) rfl ?_
  refine Steps.move (t := setupAt 6) rfl ?_
  refine Steps.move (t := setupAt 7) rfl ?_
  exact Steps.one rfl

abbrev zippedInput (m : Method) (s : StateTb) (l : TbTagVal) (i : Nat) (v : LocalSlot)
    (r : TbTagVal) :=
  m.k.atPc s 3 7 i (m.setup [unset, unset, unset, unset, live m.iter, dead, v])
    (m.tags 15 [.seq [l], .none, r])

theorem iterator (h : m.Ready s xs ys) :
    ∃ z l, Steps prog (m.start s) (m.zippedInput z l 2 unset .none) ∧
      Stable s z ∧ m.a.At z l xs := by
  have lent : ∃ u t, Steps prog (m.iterArg s 8 unset .none)
      (m.iterArg u 9 (live m.a.val) t) ∧ Stable s u ∧ Ref u bytes m.a.val t := by
    exact Borrowed.borrow (src := 1) (dst := 16) (ts' := fun t => m.tags 16 [t])
      h.left.view.ref rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u, t, loan, prior, ref⟩ := lent
  let q := m.iterArg u 9 (live m.a.val) t
  have view : Stable u q := overlay _ _
  have ready := h.keep (prior.trans view)
  let ⟨z, l, call, keep, iter⟩ := m.iterCall
    (ready.left.retag (.refl _) (ref.live.keep view.toPreserve)) ready.below
  have fit : checkValV2 m.iter ByteMir.ty_6 = true := by
    change (checkValV2 m.a.val slice && true) = true
    rw [ref.check]
    rfl
  let post := m.k.atPc z 3 7 0
    (m.setup [unset, unset, unset, unset, live m.iter, unset]) (m.tags 15 [.seq [l]])
  have built : Steps prog q post := by
    exact Steps.one (eval_core (s' := q) (s'' := z) (d := 15)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl call (write_at fit rfl rfl rfl rfl))
  have done : Steps prog post (m.zippedInput z l 2 unset .none) :=
    Steps.move (t := m.zippedInput z l 1 dead .none) rfl (Steps.one rfl)
  exact ⟨z, l, (m.prepare s).thenDo (loan.thenDo (built.thenDo done)),
    (prior.trans view).trans keep, iter⟩

end Separator.Method
