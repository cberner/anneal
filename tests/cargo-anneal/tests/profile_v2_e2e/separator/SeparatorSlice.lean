-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SeparatorRange

namespace Separator.Method

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.ReadState Anneal.MirWp.Borrowed
open Search Search.U64

variable {m : Method} {s u : StateTb} {xs ys : List UInt8} {l r : TbTagVal}

variable {n : Nat}

abbrev guards := firstGuard ++ firstGuard
abbrev cutSlots (m : Method) (n : Nat) (xs : List LocalSlot) :=
  m.afterAdd n ++ guards ++ xs ++ List.replicate (7 - xs.length) dead

abbrev cut (m : Method) (s : StateTb) (n i : Nat) (t : TbTagVal) (xs : List LocalSlot) :=
  m.k.atPc s 3 15 i
    (m.cutSlots n ([unset, unset, unset, live m.b.val] ++ xs)) (m.tags 31 [t])

abbrev cutStart (m : Method) (s : StateTb) (n : Nat) :=
  m.pc s n 15 0 (firstGuard ++ [unset, unset, unset])

theorem cutArg (h : m.Ready s xs ys) :
    ∃ u t, Steps prog (m.cutStart s n) (m.cut u n 7 t []) ∧ Stable s u ∧
      m.b.At u t ys := by
  let boot (i : Nat) := m.pc s n 15 i (guards ++ List.replicate (i-2) unset)
  have setup : Steps prog (m.cutStart s n) (boot 6) := by
    refine Steps.move (t := m.pc s n 15 1 (firstGuard ++ [unset, unset])) rfl ?_
    refine Steps.move (t := boot 2) rfl ?_
    refine Steps.move (t := boot 3) rfl ?_
    refine Steps.move (t := boot 4) rfl ?_
    refine Steps.move (t := boot 5) rfl ?_
    exact Steps.one rfl
  have loan : ∃ u t, Steps prog (boot 6) (m.cut u n 7 t []) ∧
      Stable s u ∧ Ref u bytes m.b.val t :=
    Borrowed.borrow (src := 2) (dst := 31) (ts' := fun t => m.tags 31 [t])
      h.right.view.ref rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u, t, step, keep, ref⟩ := loan
  exact ⟨u, t, setup.thenDo step, keep, h.right.retag keep.toPreserve ref.live⟩

theorem makeRange (m : Method) (s : StateTb) (t : TbTagVal) (ok : Fits n) :
    Steps prog (m.cut s n 7 t []) (m.cut s n 12 t [live (rangeTo n)]) := by
  refine Steps.move (t := m.cut s n 8 t [unset]) rfl ?_
  refine Steps.move (t := m.cut s n 9 t [unset, unset]) rfl ?_
  refine Steps.move (t := m.cut s n 10 t [unset, number n])
    (assignAt rfl rfl rfl rfl rfl rfl rfl ok.valid rfl rfl rfl rfl) ?_
  unfold rangeTo
  rw [show UInt64.ofNat n = UInt64.ofNat (BitVec.ofNat 128 n).toNat from congrArg _ ok.bits.symm]
  exact Steps.move rfl (Steps.one rfl)

abbrev piece (m : Method) (s : StateTb) (n : Nat) (t : TbTagVal) (i : Nat) (arg idx : LocalSlot) :=
  m.k.atPc s 3 16 i (m.cutSlots n [unset, unset, live (partVal m.b n), arg, idx])
    (m.tags 30 [t])

theorem shorten (h : m.Ready s xs ys) (lt : n < m.b.len.toNat) :
    ∃ z t, Steps prog (m.cutStart s n) (m.piece z n t 2 dead dead) ∧
      Stable s z ∧ View z (partVal m.b n) t (ys.take n) := by
  let ⟨u, t, step, keep, ref⟩ := cutArg (n := n) h
  have range := m.makeRange u t (fits (Nat.lt_trans lt (bound h.right)))
  let q := m.cut u n 12 t [live (rangeTo n)]
  have view : Stable u q := overlay _ _
  have ready := h.keep (keep.trans view)
  let ⟨z, w, call, after, part⟩ := indexPrefix
    (ref.keep view.toPreserve) ready.below (Nat.le_of_lt lt)
  refine ⟨z, w, (step.thenDo range).thenDo ?_, (keep.trans view).trans after, part⟩
  refine Steps.move (t := m.piece z n w 0 unset unset) ?_ ?_
  · exact eval_core (s' := q) (s'' := z) (d := 30)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl call (write_at part.check rfl rfl rfl rfl)
  exact Steps.move (t := m.piece z n w 1 unset dead) rfl (Steps.one rfl)

end Separator.Method
