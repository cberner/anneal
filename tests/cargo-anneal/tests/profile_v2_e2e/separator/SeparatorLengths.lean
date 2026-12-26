-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SeparatorCandidate

namespace Separator.Method

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.ReadState Anneal.MirWp.Borrowed
open Search Search.U64

variable {m : Method} {s u : StateTb} {xs ys : List UInt8} {l r : TbTagVal}

variable {n : Nat}

abbrev leftArg (m : Method) (s : StateTb) (n : Nat) (t : TbTagVal) :=
  m.k.atPc s 3 11 8 (m.afterAdd n ++
    [unset, number n, unset, live m.a.val] ++ List.replicate 11 dead)
    (m.tags 23 [t])

theorem leftLen (h : m.Ready s xs ys) (ok : Fits n) :
    ∃ z, Steps prog (m.pc s n 11 2 [])
      (m.pc z n 12 0 [unset, number n, number m.a.len.toNat, unset]) ∧ Stable s z := by
  have setup : Steps prog (m.pc s n 11 2 [])
      (m.pc s n 11 7 [unset, number n, unset, unset]) := by
    refine Steps.move (t := m.pc s n 11 3 [unset]) rfl ?_
    refine Steps.move (t := m.pc s n 11 4 [unset, unset]) rfl ?_
    refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl ok.valid rfl rfl rfl rfl) ?_
    refine Steps.move (t := m.pc s n 11 6 [unset, number n, unset]) rfl ?_
    exact Steps.one rfl
  have loan : ∃ u t, Steps prog (m.pc s n 11 7 [unset, number n, unset, unset])
      (m.leftArg u n t) ∧ Stable s u ∧ Ref u bytes m.a.val t :=
    Borrowed.borrow (src := 1) (dst := 23) (ts' := fun t => m.tags 23 [t])
      h.left.view.ref rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u, t, step, prior, ref⟩ := loan
  let q := m.leftArg u n t
  have view : Stable u q := overlay _ _
  have ready := h.keep (prior.trans view)
  let ⟨z, call, after⟩ := measure (a := m.a) (ref.keep view.toPreserve) ready.below 22
  refine ⟨z, setup.thenDo (step.thenDo (Steps.one ?_)), (prior.trans view).trans after⟩
  exact eval_core (s' := q) (s'' := z) (d := 22)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl call
    (write_at (fits (bound h.left)).valid rfl rfl rfl rfl)

theorem leftTest (h : m.Ready s xs ys) (ok : Fits n) :
    ∃ z, Steps prog (m.pc s n 11 2 [])
      (m.pc z n (if n < m.a.len.toNat then 13 else 18) 0
        [unset, unset, unset]) ∧ Stable s z := by
  let ⟨z, step, keep⟩ := leftLen h ok
  refine ⟨z, step.thenDo ?_, keep⟩
  let b := decide (n < m.a.len.toNat)
  refine Steps.move (t := m.pc z n 12 1 [unset, number n, number m.a.len.toNat]) rfl ?_
  refine Steps.move (t := m.pc z n 12 2 [flag b, unset, unset]) ?_ ?_
  · exact assignAt rfl rfl rfl rfl rfl rfl
      (binary (.inl rfl) rfl rfl (less ok (fits (bound h.left)))) rfl rfl rfl rfl rfl
  unfold b
  by_cases smaller : n < m.a.len.toNat
  · rw [ite_eq_left smaller, decide_eq_true smaller]
    exact Steps.one rfl
  · rw [ite_eq_right smaller, decide_eq_false smaller]
    exact Steps.one rfl

-- The first condition's Boolean remains live across the second test.
abbrev firstGuard : List LocalSlot := [unset, dead, dead, dead]

abbrev rightArg (m : Method) (s : StateTb) (n : Nat) (t : TbTagVal) :=
  m.k.atPc s 3 13 8 (m.afterAdd n ++
    (firstGuard ++ [unset, number n, unset, live m.b.val]) ++ List.replicate 7 dead)
    (m.tags 27 [t])

theorem rightLen (h : m.Ready s xs ys) (ok : Fits n) :
    ∃ z, Steps prog (m.pc s n 13 0 [unset, unset, unset])
      (m.pc z n 14 0 (firstGuard ++ [unset, number n, number m.b.len.toNat, unset])) ∧
      Stable s z := by
  have setup : Steps prog (m.pc s n 13 0 [unset, unset, unset])
      (m.pc s n 13 7 (firstGuard ++ [unset, number n, unset, unset])) := by
    refine Steps.move (t := m.pc s n 13 1 [unset, unset]) rfl ?_
    refine Steps.move (t := m.pc s n 13 2 [unset]) rfl ?_
    refine Steps.move (t := m.pc s n 13 3 (firstGuard ++ [unset])) rfl ?_
    refine Steps.move (t := m.pc s n 13 4 (firstGuard ++ [unset, unset])) rfl ?_
    refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl ok.valid rfl rfl rfl rfl) ?_
    refine Steps.move (t := m.pc s n 13 6 (firstGuard ++ [unset, number n, unset])) rfl ?_
    exact Steps.one rfl
  have loan : ∃ u t, Steps prog (m.pc s n 13 7 (firstGuard ++ [unset, number n, unset, unset]))
      (m.rightArg u n t) ∧ Stable s u ∧ Ref u bytes m.b.val t :=
    Borrowed.borrow (src := 2) (dst := 27) (ts' := fun t => m.tags 27 [t])
      h.right.view.ref rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u, t, step, prior, ref⟩ := loan
  let q := m.rightArg u n t
  have view : Stable u q := overlay _ _
  have ready := h.keep (prior.trans view)
  let ⟨z, call, after⟩ := measure (a := m.b) (ref.keep view.toPreserve) ready.below 26
  refine ⟨z, setup.thenDo (step.thenDo (Steps.one ?_)), (prior.trans view).trans after⟩
  exact eval_core (s' := q) (s'' := z) (d := 26)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl call
    (write_at (fits (bound h.right)).valid rfl rfl rfl rfl)

theorem rightTest (h : m.Ready s xs ys) (ok : Fits n) :
    ∃ z, Steps prog (m.pc s n 13 0 [unset, unset, unset])
      (m.pc z n (if n < m.b.len.toNat then 15 else 17) 0
        (firstGuard ++ [unset, unset, unset])) ∧ Stable s z := by
  let ⟨z, step, keep⟩ := rightLen h ok
  refine ⟨z, step.thenDo ?_, keep⟩
  let b := decide (n < m.b.len.toNat)
  refine Steps.move (t := m.pc z n 14 1 (firstGuard ++ [unset, number n, number m.b.len.toNat])) rfl ?_
  refine Steps.move (t := m.pc z n 14 2 (firstGuard ++ [flag b, unset, unset])) ?_ ?_
  · exact assignAt rfl rfl rfl rfl rfl rfl
      (binary (.inl rfl) rfl rfl (less ok (fits (bound h.right)))) rfl rfl rfl rfl rfl
  unfold b
  by_cases smaller : n < m.b.len.toNat
  · rw [ite_eq_left smaller, decide_eq_true smaller]
    exact Steps.one rfl
  · rw [ite_eq_right smaller, decide_eq_false smaller]
    exact Steps.one rfl

end Separator.Method
