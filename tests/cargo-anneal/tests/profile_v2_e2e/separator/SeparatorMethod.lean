-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SeparatorBorrowed

namespace Separator.Method

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.ReadState Anneal.MirWp.Borrowed
open Search Search.U64

variable {m : Method} {s u : StateTb} {xs ys : List UInt8} {l r : TbTagVal}

open Anneal.Redb.KeyOrder (common)

abbrev chosen (m : Method) (n : Nat) :=
  if n < m.a.len.toNat ∧ n < m.b.len.toNat then partVal m.b n else m.a.val

theorem choose (h : m.Ready s xs ys) {n : Nat} (ok : Fits n) :
    ∃ z t raw, Steps prog (m.pc s n 11 2 []) (m.done z (m.chosen n) t) ∧
      Stable s z ∧ View z (m.chosen n) t raw := by
  let ⟨u, test, keep⟩ := leftTest h ok
  unfold chosen
  by_cases left : n < m.a.len.toNat
  · rw [ite_eq_left left] at test
    let ⟨w, other, after⟩ := rightTest (h.keep keep) ok
    have both := test.thenDo other
    have prior := keep.trans after
    by_cases right : n < m.b.len.toNat
    · rw [ite_eq_left right] at both
      rw [ite_eq_left (And.intro left right)]
      let ⟨z, t, cut, last, view⟩ := partialKey (h.keep prior) right
      exact ⟨z, t, _, both.thenDo cut, prior.trans last, view⟩
    · rw [ite_eq_right right] at both
      rw [ite_eq_right (fun cond => right cond.2)]
      let ⟨z, t, borrow, last, view⟩ := full (h.keep prior) n unset (.inr rfl)
      refine ⟨z, t, _, both.thenDo ?_, prior.trans last, view⟩
      refine Steps.move (t := m.pc w n 17 1 (firstGuard ++ [unset, unset])) rfl ?_
      refine Steps.move (t := m.pc w n 17 2 guards) rfl ?_
      exact Steps.move rfl borrow
  · rw [ite_eq_right left] at test
    rw [ite_eq_right (fun cond => left cond.1)]
    let ⟨z, t, borrow, last, view⟩ := full (h.keep keep) n dead (.inl rfl)
    refine ⟨z, t, _, test.thenDo ?_, keep.trans last, view⟩
    refine Steps.move (t := m.pc u n 18 1 [unset, unset]) rfl ?_
    refine Steps.move (t := m.pc u n 18 2 [unset]) rfl ?_
    exact Steps.move rfl borrow

noncomputable abbrev answer (m : Method) (xs ys : List UInt8) :=
  select m.a.ptr m.a.len m.b.ptr m.b.len (common xs ys)

-- At the return terminator the borrowed result is still readable, and
-- all temporary allocations and protected callback frames are gone.
theorem run (h : m.Ready s xs ys) :
    ∃ z t raw, Steps prog (m.start s) (m.done z (m.answer xs ys) t) ∧
      Progress s z ∧ View z (m.answer xs ys) t raw := by
  let ⟨u, start, keep⟩ := count h
  have fit : Fits (common xs ys + 1) := Nat.lt_of_le_of_lt h.small (by decide)
  let ⟨z, t, raw, test, after, view⟩ := choose (h.grow keep) fit
  exact ⟨z, t, raw, start.thenDo ((m.increment u h.small).thenDo test),
    keep.trans (.stable after), view⟩

end Separator.Method
