-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirSymExec.V2.Program.Arithmetic

public section

/-!
# Passing plain values to a direct call

Construct the three obligations for a list of scalar arguments together.
Options carry their own tag, and a present integer has no access spans. No
fact about the caller's allocation list is needed.
-/

namespace Anneal.MirSymExec.V2.ProgramExec

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp

theorem unsigned_inv {v : Val} {w : IntWidth}
    (h : checkValV2 v (.int w false) = true) :
    ∃ x, v = unsigned w x ∧ x.toNat < intWidthModulus w := by
  let ⟨x, he, ht⟩ := checkValV2_int_iff.mp h
  refine ⟨x, he, ?_⟩
  have heq := toNat_truncateBits w x
  rw [ht] at heq
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq heq)
    (Nat.mod_lt _ (intWidth_modulus_pos _))

theorem option_inv {v : Val} {ty : MirTy}
    (h : checkValV2 v (.option ty) = true) :
    ∃ o, v = .optionVal o ∧ checkValV2 (.optionVal o) (.option ty) = true := by
  cases checkValV2_option_iff.mp h with
  | inl hh => cases hh; exact ⟨none, rfl, h⟩
  | inr hh => let ⟨w, he, _⟩ := hh; cases he; exact ⟨some w, rfl, h⟩

structure PlainArgs (m : MemoryState) (ts : List MirTy) (vs : List Val) : Prop where
  types : checkArgsMatchV2 vs ts = true
  refs : refsValidInMemList m ts vs = true
  heap : tyListHasNestedHeapHandleV2 ts = false
  empty : refAccessSpansList ts vs = []

namespace PlainArgs

theorem disjoint {m : MemoryState} {ts : List MirTy} {vs : List Val}
    (h : PlainArgs m ts vs) :
    spansPairwiseDisjoint (valueAccessSpansList m ts vs) = true := by
  unfold valueAccessSpansList
  rw [h.heap, ite_bool_true (b := !false) rfl, h.empty,
    byteViewSpansV2_of_empty m h.empty]
  cases ts.any isByteViewRefV2 <;> rfl

theorem nil (m : MemoryState) : PlainArgs m [] [] :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem cons {m : MemoryState} {ts : List MirTy} {vs : List Val}
    (h : PlainArgs m ts vs) {ty : MirTy} {v : Val}
    (hv : checkValV2 v ty = true) (hr : refsValidInMem m ty v = true)
    (hh : tyHasNestedHeapHandleV2 ty = false) (he : refAccessSpans ty v = []) :
    PlainArgs m (ty :: ts) (v :: vs) := by
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨hv, h.types⟩,
    (Bool.and_eq_true _ _).mpr ⟨hr, h.refs⟩, ?_, ?_⟩
  · unfold tyListHasNestedHeapHandleV2
    rw [hh, h.heap]
    rfl
  · unfold refAccessSpansList
    rw [he, h.empty]
    rfl

theorem uint {m : MemoryState} {ts : List MirTy} {vs : List Val}
    (h : PlainArgs m ts vs) {w : IntWidth} {x : BitVec 128}
    (hx : x.toNat < intWidthModulus w) :
    PlainArgs m (.int w false :: ts) (unsigned w x :: vs) :=
  h.cons (unsigned_ok hx) rfl rfl rfl

theorem optInt {m : MemoryState} {ts : List MirTy} {vs : List Val}
    (h : PlainArgs m ts vs) {w : IntWidth} {s : Bool} {o : Option Val}
    (ho : checkValV2 (.optionVal o) (.option (.int w s)) = true) :
    PlainArgs m (.option (.int w s) :: ts) (.optionVal o :: vs) := by
  cases o with
  | none => exact h.cons ho rfl rfl rfl
  | some v =>
    let ⟨_, he, _⟩ := checkValV2_int_iff.mp
      (show checkValV2 v (.int w s) = true from ho)
    cases he
    exact h.cons ho rfl rfl rfl

end PlainArgs

/-- Conjunction of type checks when copying the arguments into temporaries
in order before making a call. Any other effects remain to be proved. -/
@[expose] def copyChecks (rest : Prop) : List MirTy → List Val → Prop
  | [], [] => rest
  | ty :: ts, v :: vs => checkValV2 v ty = true ∧ copyChecks rest ts vs
  | _, _ => False

theorem copy_checks {ts : List MirTy} {vs : List Val} {rest : Prop}
    (h : checkArgsMatchV2 vs ts = true) (k : rest) : copyChecks rest ts vs := by
  induction ts generalizing vs with
  | nil =>
    rw [checkArgsMatchV2_nil_iff.mp h]
    exact k
  | cons t ts ih =>
    let ⟨v, vs, he, hv, ht⟩ := checkArgsMatchV2_cons_iff.mp h
    rw [he]
    exact ⟨hv, ih ht⟩

end Anneal.MirSymExec.V2.ProgramExec
