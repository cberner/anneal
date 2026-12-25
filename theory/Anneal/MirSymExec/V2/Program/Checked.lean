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
public import Anneal.MirSymExec.V2.Program.Contract
public import Anneal.MirSymExec.V2.Program.Tags

public section

/-!
# Checked arithmetic on a symbolic path

A successful assertion justifies replacing the machine result by an
unbounded calculation. Keep the failed assertion as a separate obligation.
For a multiply followed by an addition either failure implies a bound on the
same mathematical sum.
-/

namespace Anneal.MirSymExec.V2.ProgramExec

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp

@[expose] noncomputable def pack (w : IntWidth) (n : Nat) : BitVec 128 :=
  BitVec.ofNat 128 (HMod.hMod n (intWidthModulus w))

theorem fits_pack (w : IntWidth) (n : Nat) :
    (pack w n).toNat < intWidthModulus w :=
  Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt n (intWidth_modulus_pos _))

theorem pack_small {w : IntWidth} {n : Nat} (h : n < intWidthModulus w) :
    (pack w n).toNat = n := by
  have hx := Nat.lt_of_lt_of_le h (intWidthModulus_le_pow_128 w)
  unfold pack
  rw [Nat.mod_eq_of_lt h]
  exact Nat.mod_eq_of_lt hx

private theorem pass {m n : Nat} (h : (decide (m ≤ n) == false) = true) :
    n < m :=
  Nat.lt_of_not_ge (of_decide_eq_false (eq_of_beq h))

private theorem fail {m n : Nat} (h : (decide (m ≤ n) == false) = false) :
    m ≤ n := by
  cases he : decide (m ≤ n) with
  | true => exact of_decide_eq_true he
  | false => rw [he] at h; cases h

@[expose] noncomputable def checkedTree (w : IntWidth)
    (x y : BitVec 128) (op : BinOp) (z : Nat)
    (ok bad : Plan Transition) : Plan Transition :=
  .require (evalBinOp op (unsigned w x) (unsigned w y) = .ok (checked w z))
    (.require (checkValV2 (checked w z) (.tuple [.int w false, .bool]) = true)
      (.branch (decide (intWidthModulus w ≤ z) == false) ok bad))

theorem checked_step {x y : BitVec 128} {op : BinOp} {z : Nat} {w : IntWidth}
    {ok bad : Plan Transition} {goal : Transition → Prop}
    (he : evalBinOp op (unsigned w x) (unsigned w y) = .ok (checked w z))
    (yes : z < intWidthModulus w → ok.Holds goal)
    (no : intWidthModulus w ≤ z → bad.Holds goal) :
    (checkedTree w x y op z ok bad).Holds goal :=
  ⟨he, checked_ok _ _, splitPath (fun ht => yes (pass ht))
    (fun ht => no (fail ht))⟩

/-- The `ok` plan resumes with the packed sum in the accumulator. This plan
accounts for both assignments, including the type checks on projection from
the two overflow pairs. -/
@[expose] noncomputable def scaledAdd (w : IntWidth)
    (x factor acc : BitVec 128) (ok bad₁ bad₂ : Plan Transition) :
    Plan Transition :=
  let prod := x.toNat * factor.toNat
  let amt := acc.toNat + (pack w prod).toNat
  checkedTree w x factor .mulWithOverflow prod
    (.require (checkValV2 (scalarResult w prod) (.int w false) = true)
      (checkedTree w acc (pack w prod) .addWithOverflow amt
        (.require (checkValV2 (scalarResult w amt) (.int w false) = true)
          ok) bad₂)) bad₁

theorem scaled_add {w : IntWidth} {x factor acc : BitVec 128}
    {goal : Transition → Prop} {ok bad₁ bad₂ : Plan Transition}
    (hx : x.toNat < intWidthModulus w)
    (hf : factor.toNat < intWidthModulus w)
    (ha : acc.toNat < intWidthModulus w)
    (yes : let next := pack w (acc.toNat + (pack w (x.toNat * factor.toNat)).toNat)
           next.toNat < intWidthModulus w →
           next.toNat = acc.toNat + x.toNat * factor.toNat → ok.Holds goal)
    (no₁ : intWidthModulus w ≤ acc.toNat + x.toNat * factor.toNat →
      bad₁.Holds goal)
    (no₂ : intWidthModulus w ≤ acc.toNat + x.toNat * factor.toNat →
      bad₂.Holds goal) :
    (scaledAdd w x factor acc ok bad₁ bad₂).Holds goal := by
  apply checked_step (evalBinOp_mulWithOverflow_unsigned_eq w hx hf)
  · intro h
    refine ⟨scalar_ok _ _, ?_⟩
    apply checked_step (evalBinOp_addWithOverflow_unsigned_eq w ha
      (fits_pack _ _))
    · intro ht
      refine ⟨scalar_ok _ _, yes (fits_pack _ _) ?_⟩
      rw [pack_small ht, pack_small h]
    · intro ht
      rw [pack_small h] at ht
      exact no₂ ht
  · intro ht
    exact no₁ (Nat.le_trans ht (Nat.le_add_left _ _))

/-- Skip or charge the scaled term. Both continuations give the updated
accumulator the same mathematical interpretation, so a proof may resume
with the same rule on both paths. -/
theorem unless_scaled {w : IntWidth} {x factor acc : BitVec 128} (skip : Bool)
    {goal : Transition → Prop} {ok bypass bad₁ bad₂ : Plan Transition}
    (hx : x.toNat < intWidthModulus w)
    (hf : factor.toNat < intWidthModulus w)
    (ha : acc.toNat < intWidthModulus w)
    (no₁ : intWidthModulus w ≤ acc.toNat + (if skip then 0 else
      x.toNat * factor.toNat) → bad₁.Holds goal)
    (no₂ : intWidthModulus w ≤ acc.toNat + (if skip then 0 else
      x.toNat * factor.toNat) → bad₂.Holds goal)
    (yes : let next := pack w (acc.toNat + (pack w (x.toNat * factor.toNat)).toNat)
           next.toNat < intWidthModulus w →
           next.toNat = acc.toNat + (if skip then 0 else x.toNat * factor.toNat) →
           ok.Holds goal)
    (other : let next := acc
             next.toNat < intWidthModulus w →
             next.toNat = acc.toNat + (if skip then 0 else x.toNat * factor.toNat) →
             bypass.Holds goal) :
    (Plan.branch (!skip)
      (.require (checkValV2 (unsigned w x) (.int w false) = true)
        (.require (checkValV2 (unsigned w factor) (.int w false) = true)
          (scaledAdd w x factor acc ok bad₁ bad₂))) bypass).Holds goal := by
  cases skip with
  | true => exact other ha rfl
  | false =>
    exact ⟨unsigned_ok hx, unsigned_ok hf, scaled_add hx hf ha yes no₁ no₂⟩

theorem compare_packed {p : Program} {post : TerminalOut → Prop}
    {link : Link} {cm : CallerMemory} {w : IntWidth} {x y : Nat}
    (cmp : Nat → Nat → Bool) (hx : x < intWidthModulus w)
    (hy : y < intWidthModulus w)
    (h : Accepts p link post (.returned ⟨.bool (cmp x y), cm⟩)) :
    Accepts p link post (.returned
      ⟨.bool (cmp (pack w x).toNat (pack w y).toNat), cm⟩) := by
  rw [pack_small hx, pack_small hy]
  exact h

/-- Compare a packed result to an unsigned bound, then short-circuit
the right operand of `&&` if the comparison fails. -/
theorem and_le {p : Program} {k : Link} {post : TerminalOut → Prop}
    {cm : CallerMemory} {w : IntWidth} {n : Nat} {y : BitVec 128}
    {other : Bool} {yes no : Plan Transition}
    (hn : n < intWidthModulus w) (hy : y.toNat < intWidthModulus w)
    (h : Accepts p k post
      (.returned ⟨.bool (decide (n ≤ y.toNat) && other), cm⟩))
    (t : Accepts p k post (.returned ⟨.bool other, cm⟩) →
      yes.Holds (Continues p post))
    (e : Accepts p k post (.returned ⟨.bool false, cm⟩) →
      no.Holds (Continues p post)) :
    let b := decide ((pack w n).toNat ≤ y.toNat)
    checkValV2 (scalarResult w n) (.int w false) = true ∧
    checkValV2 (unsigned w y) (.int w false) = true ∧
    evalBinOp .le (scalarResult w n) (unsigned w y) = .ok (.bool b) ∧
    checkValV2 (.bool b) .bool = true ∧
    (Plan.branch b yes no).Holds (Continues p post) := by
  refine ⟨scalar_ok _ _, unsigned_ok hy, le_unsigned (fits_pack _ _) hy,
    rfl, ?_⟩
  rw [← pack_small hn] at h
  apply return_branch (fun b => b && other) h
  · intro _ h'
    exact t h'
  · intro _ h'
    exact e h'

/-- Compose a fresh shared borrow of an integer option with the first
read of its tag. Leave the spill available to the continuation. -/
theorem borrow_none {w : IntWidth} {o : Option Val}
    {cm : CallerMemory} {m : MemoryState} {rest : Prop}
    (hm : SpillPrefix cm m)
    (ho : checkValV2 (.optionVal o) (.option (.int w false)) = true)
    (k : SpillPrefix cm
      (spill m (.option (.int w false)) (.optionVal o) (optionLayout w)) →
      rest) :
    let ty := MirTy.int w false
    let v := Val.optionVal o
    let l := optionLayout w
    let ms := spill m (.option ty) v l
    (Fresh m ∧ Readable (.option ty) v l) ∧
    checkValV2 (.ptr (pointer m)) (.ref .shared (.option ty)) = true ∧
    execCoreCallOpWithMemOutcome ms (.optionIsNone ty)
      [(.ref .shared (.option ty), .ptr (pointer m))] .bool =
      .ok (.bool (!o.isSome)) ms ∧
    checkValV2 (.bool (!o.isSome)) .bool = true ∧ rest := by
  have hr := readable_int_option w false o ho
  refine ⟨⟨hm.fresh, hr⟩, ?_, option_isNone (load_option hm.fresh hr ?_ ?_)
    ?_, rfl, k (hm.push _ _ _)⟩ <;> cases w <;> rfl

@[expose] noncomputable def checkedSum (w : IntWidth) (cm : CallerMemory)
    (n : Nat) : TerminalOut :=
  if n < intWidthModulus w then .returned ⟨scalarResult w n, cm⟩
  else .aborted cm

theorem checkedSum_eq (w : IntWidth) (cm : CallerMemory) (n : Nat) :
    checkedSum w cm n = if n < intWidthModulus w then
      .returned ⟨unsigned w (BitVec.ofNat 128 n), cm⟩ else .aborted cm := by
  unfold checkedSum
  cases Nat.lt_or_ge n (intWidthModulus w) with
  | inl h =>
    rw [ite_eq_left h, ite_eq_left h]
    unfold scalarResult
    rw [Nat.mod_eq_of_lt h]
    rfl
  | inr h => rw [ite_eq_right (Nat.not_lt_of_ge h),
      ite_eq_right (Nat.not_lt_of_ge h)]

@[expose] def addTerms (n : Nat) (xs : List Nat) := xs.foldl Nat.add n

theorem addTerms_le (xs : List Nat) (n : Nat) : n ≤ addTerms n xs := by
  induction xs generalizing n with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (Nat.le_add_right _ _) (ih _)

/-- A checked term in a left-associated sum of unsigned integers.
No bound on the remaining terms is needed. If a product or addition
overflows, the full sum also overflows. -/
theorem charge_scaled {w : IntWidth} {x factor acc : BitVec 128}
    {p : Program} {post : TerminalOut → Prop} {k : Link}
    {cm : CallerMemory} {m : MemoryState} {ok bypass : Plan Transition}
    (skip : Bool) (rest : List Nat)
    (hx : x.toNat < intWidthModulus w)
    (hf : factor.toNat < intWidthModulus w)
    (ha : acc.toNat < intWidthModulus w)
    (hm : SpillPrefix cm m)
    (h : Accepts p k post (checkedSum w cm (addTerms
      (acc.toNat + (if skip then 0 else x.toNat * factor.toNat)) rest)))
    (yes : let next := pack w (acc.toNat + (pack w (x.toNat * factor.toNat)).toNat)
           next.toNat < intWidthModulus w →
           Accepts p k post (checkedSum w cm (addTerms next.toNat rest)) →
           ok.Holds (Continues p post))
    (other : let next := acc
             next.toNat < intWidthModulus w →
             Accepts p k post (checkedSum w cm (addTerms next.toNat rest)) →
             bypass.Holds (Continues p post)) :
    let bad : Plan Transition :=
      .leaf (.done (.aborted (extractCallerMemory cm m)))
    (Plan.branch (!skip)
      (.require (checkValV2 (unsigned w x) (.int w false) = true)
        (.require (checkValV2 (unsigned w factor) (.int w false) = true)
          (scaledAdd w x factor acc ok bad bad))) bypass).Holds
      (Continues p post) := by
  have abort : intWidthModulus w ≤ acc.toNat +
      (if skip then 0 else x.toNat * factor.toNat) →
      post (.aborted (extractCallerMemory cm m)) := by
    intro hover
    unfold checkedSum at h
    have hl := Nat.le_trans hover (addTerms_le rest _)
    rw [ite_eq_right (Nat.not_lt_of_ge hl)] at h
    rw [hm.abort]
    exact accepts_abort h
  intro bad
  apply unless_scaled skip hx hf ha
  · exact abort
  · exact abort
  · intro next hs he
    apply yes hs
    change Accepts _ _ _ (checkedSum _ _ (addTerms next.toNat _))
    rw [he]
    exact h
  · intro next hs he
    apply other hs
    change Accepts _ _ _ (checkedSum _ _ (addTerms next.toNat _))
    rw [he]
    exact h

theorem finish_add {w : IntWidth} {x acc : BitVec 128}
    {p : Program} {post : TerminalOut → Prop} {k : Link}
    {cm : CallerMemory} {m : MemoryState} {ok : Plan Transition}
    (hm : SpillPrefix cm m)
    (ha : acc.toNat < intWidthModulus w)
    (hx : x.toNat < intWidthModulus w)
    (h : Accepts p k post (checkedSum w cm (acc.toNat + x.toNat)))
    (yes : Accepts p k post
      (.returned ⟨scalarResult w (acc.toNat + x.toNat), cm⟩) →
      ok.Holds (Continues p post)) :
    let z := acc.toNat + x.toNat
    (checkedTree w acc x .addWithOverflow z
      (.require (checkValV2 (scalarResult w z) (.int w false) = true)
        ok)
      (.leaf (.done (.aborted (extractCallerMemory cm m))))).Holds
      (Continues p post) := by
  unfold checkedSum at h
  apply checked_step (evalBinOp_addWithOverflow_unsigned_eq w ha hx)
  · intro ht
    rw [ite_eq_left ht] at h
    exact ⟨scalar_ok _ _, yes h⟩
  · intro ht
    rw [ite_eq_right (Nat.not_lt_of_ge ht)] at h
    change post (.aborted (extractCallerMemory cm m))
    rw [hm.abort]
    exact accepts_abort h

end Anneal.MirSymExec.V2.ProgramExec
