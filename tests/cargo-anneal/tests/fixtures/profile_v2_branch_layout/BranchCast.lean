-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BranchCastSeries

namespace BranchCast
open Spec BranchBuild BuilderBudget
open Narrow (Pass branchChecks)

-- Bind the call to the same prefix and row as PageLog.BranchCalls.
def Row (c : Config) (old : Bytes) (ps : List Page) (ks : List Bytes)
    (sums : Checksums) (i : Nat) (page key : Bytes) (child : Page) :=
  buildThrough false c.keyWidth ps ks sums old i = some (i, page) ∧
    ks[i]? = some key ∧ ps[i + 1]? = some child ∧
    Operand c.keyWidth ks i page key child (sums (i + 1))

def Wrote (c : Config) (old : Bytes) (ps : List Page) (ks : List Bytes)
    (sums : Checksums) (i : Nat) :=
  Converted c.keyWidth ks i ∧
    ∃ page key child, Row c old ps ks sums i page key child ∧
      Image c old ps ks sums i page ∧
      RawExec.Step c.keyWidth ks.length i page key child (sums (i + 1))

structure Complete (c : Config) (old : Bytes) (ps : List Page) (ks : List Bytes)
    (sums : Checksums) : Prop where
  series : Successful c old ps ks sums
  calls : PageLog.BranchCalls c old ps ks sums
  writes : ∀ i, i < ks.length → Wrote c old ps ks sums i
  pass : Pass (branchChecks c ks)

structure FirstFailure (c : Config) (old : Bytes) (ps : List Page)
    (ks : List Bytes) (sums : Checksums) (i : Nat) : Prop where
  index : i < ks.length
  earlier : ∀ j, j < i → Wrote c old ps ks sums j
  call : ∃ page key child, Row c old ps ks sums i page key child ∧
    Image c old ps ks sums i page ∧
    Failed c.keyWidth ks i page key child (sums (i + 1))
  blocked : ∀ m, ¬ Through c old ps ks sums (i + 1) m
  denied : ¬ Pass (branchChecks c ks)

variable {c : Config} {p : Page} {old page key : Bytes} {ps : List Page}
  {ks : List Bytes} {sums : Checksums} {child : Page} {i : Nat}

theorem FirstFailure.noSuccess (h : FirstFailure c old ps ks sums i) :
    ¬ Successful c old ps ks sums := by
  intro finished
  let ⟨_, last⟩ := finished
  let ⟨m, ran⟩ := last.earlier (i := i + 1) h.index
  exact h.blocked m ran

theorem FirstFailure.noCalls (h : FirstFailure c old ps ks sums i) :
    ¬ PageLog.BranchCalls c old ps ks sums := by
  intro calls
  let ⟨_, _, _, row, image, _⟩ := h.call
  let ⟨_, _, _, prev, atKey, atChild, call⟩ := calls.2.1 i h.index
  rw [row.1] at prev
  cases Option.some.inj prev
  let ⟨_, _, next⟩ := image.next atKey atChild call
  exact h.blocked _ ((next _).mpr rfl)

-- The byte model is advanced only along successful calls, so its table
-- invariant never supplies a truncated u32 to the next iteration.
private structure Reached (c : Config) (old : Bytes) (ps : List Page)
    (ks : List Bytes) (sums : Checksums) (i : Nat) (page : Bytes) : Prop where
  fit : PageInput.fits c.keyWidth
  first : ∃ child, ps[0]? = some child ∧
    RawExec.First c.keyWidth ks.length (newPage false c.keyWidth ks.length old)
      child (sums 0)
  model : buildThrough false c.keyWidth ps ks sums old i = some (i, page)
  initialized : Prefix c.keyWidth ps ks sums old i page
  prior : c.keyWidth = none → keyAt c.keyWidth ks i < 4294967296
  image : Image c old ps ks sums i page
  earlier : ∀ j, j < i → Wrote c old ps ks sums j

private theorem beginWrites (grant : Buffer c p old (size c.keyWidth ks))
    (ne : ks ≠ []) (narrow : ks.length < 65536) (width : Width c.keyWidth ks)
    (arity : ps.length = ks.length + 1) (valid : PageLog.childrenValid ps)
    (sums : Checksums) : ∃ page, Reached c old ps ks sums 0 page := by
  have count := List.length_pos_iff.mpr ne
  have first : 0 < ps.length := by rw [arity]; exact Nat.zero_lt_succ _
  have found := List.getElem?_eq_getElem first
  have space : dataStart c.keyWidth ks.length ≤ old.length :=
    Nat.le_trans (Nat.le_add_right _ _) grant.room
  have len := (new_page false space).1
  have fit := widthFits width (List.getElem?_eq_getElem count)
    (Narrow.capacity grant)
  have call := RawProof.first (page := newPage false c.keyWidth ks.length old)
    fit narrow (by rw [len]; exact grant.slice)
    (by rw [len]; exact Nat.le_trans (Nat.le_add_right _ _) space)
    (valid _ (List.mem_of_getElem? found)) (sums 0)
  refine ⟨_, fit, ⟨_, found, call⟩, ?_,
    write_first_page grant.room found false sums, ?_, Image.first found call,
    fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
  · rw [buildThrough, found]
    dsimp only
    rw [ite_eq_left (And.intro count narrow)]
  · intro variableWidth
    rw [variableWidth]
    change 8 + 24 * (ks.length + 1) + 4 * ks.length < 4294967296
    exact Nat.lt_of_le_of_lt (Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left 24 narrow) 8)
      (Nat.mul_le_mul_left 4 (Nat.le_of_lt narrow))) (by decide)

private theorem Reached.next (h : Reached c old ps ks sums i page)
    (lt : i < ks.length) (row : Row c old ps ks sums i page key child)
    (call : RawExec.Step c.keyWidth ks.length i page key child (sums (i + 1)))
    (converted : Converted c.keyWidth ks i)
    (after : Prefix c.keyWidth ps ks sums old (i + 1)
      (writeNthKey c.keyWidth ks.length i page key child (sums (i + 1)))) :
    ∃ out, Reached c old ps ks sums (i + 1) out := by
  let ⟨model, atKey, atChild, _⟩ := row
  refine ⟨_, h.fit, h.first, ?_, after, fun eq => (converted eq).1,
    h.image.next atKey atChild call, ?_⟩
  · rw [buildThrough, model, atKey, atChild]
    dsimp only
    rw [ite_eq_left (show i < ks.length ∧ i = i from ⟨lt, rfl⟩)]
  · intro j hj
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with
    | inl eq =>
      subst j
      exact ⟨converted, page, key, child, row, h.image, call⟩
    | inr smaller => exact h.earlier j smaller

private theorem Reached.complete (h : Reached c old ps ks sums ks.length page)
    (grant : Buffer c p old (size c.keyWidth ks))
    (ne : ks ≠ []) (narrow : ks.length < 65536) :
    Complete c old ps ks sums := by
  let ⟨_, _, ran⟩ := h.image
  have pass := (Narrow.branch c ks ne (Nat.lt_trans narrow (by decide))
    (Narrow.capacity grant)).2.2.1
  have ends : BranchEnds c ks := by
    intro variableWidth
    rw [← keys_end]
    exact h.prior variableWidth
  refine ⟨⟨_, (ran _).mpr rfl⟩, ⟨h.first, ?_, ?_⟩, h.earlier,
    pass.mpr ⟨Nat.le_of_lt_succ narrow, ends⟩⟩
  · intro i hi
    let ⟨_, page, key, child, row, _, call⟩ := h.earlier i hi
    exact ⟨page, key, child, row.1, row.2.1, row.2.2.1, call⟩
  · refine ⟨page, ?_, RawProof.finish h.fit narrow ?_⟩
    · rw [build, h.model]
      dsimp only
      rw [ite_eq_left rfl]
    · rw [h.initialized.capacity]
      exact grant.slice

-- No premise constrains the absolute ends. If a call fails, the image in
-- FirstFailure identifies the exact receiver and page passed to that call.
theorem dichotomy (grant : Buffer c p old (size c.keyWidth ks))
    (ne : ks ≠ []) (narrow : ks.length < 65536) (width : Width c.keyWidth ks)
    (arity : ps.length = ks.length + 1) (valid : PageLog.childrenValid ps)
    (sums : Checksums) :
    Complete c old ps ks sums ∨ ∃ i, FirstFailure c old ps ks sums i := by
  have run (j : Nat) (hj : j ≤ ks.length) :
      (∃ page, Reached c old ps ks sums j page) ∨
      ∃ i, FirstFailure c old ps ks sums i := by
    induction j with
    | zero => exact .inl (beginWrites grant ne narrow width arity valid sums)
    | succ i ih =>
      cases ih (Nat.le_of_lt hj) with
      | inr stopped => exact .inr stopped
      | inl prev =>
        let ⟨page, h⟩ := prev
        have next : i + 1 < ps.length := by
          rw [arity]
          exact Nat.succ_le_succ hj
        have atKey := List.getElem?_eq_getElem (l := ks) (i := i) hj
        have atChild := List.getElem?_eq_getElem next
        let ⟨operand, outcome⟩ := step narrow grant.slice grant.room width
          h.initialized h.prior atKey atChild
          (valid _ (List.mem_of_getElem? atChild))
        have row : Row c old ps ks sums i page ks[i] ps[i + 1] :=
          ⟨h.model, atKey, atChild, operand⟩
        cases outcome with
        | inl done =>
          exact .inl (h.next hj row done.1 done.2.1 done.2.2)
        | inr failure =>
          refine .inr ⟨i, hj, h.earlier, ⟨_, _, _, row, h.image, failure⟩,
            fun _ => h.image.blocks atKey atChild failure, ?_⟩
          intro pass
          have ends := ((Narrow.branch c ks ne (Nat.lt_trans narrow (by decide))
            (Narrow.capacity grant)).2.2.1.mp pass).2
          have bound := (key_range c.keyWidth atKey).2
          exact Nat.not_lt_of_ge failure.2.1
            (Nat.lt_of_le_of_lt bound (ends failure.1))
  cases run ks.length (Nat.le_refl _) with
  | inl done =>
    let ⟨_, h⟩ := done
    exact .inl (h.complete grant ne narrow)
  | inr stopped => exact .inr stopped

theorem success (grant : Buffer c p old (size c.keyWidth ks))
    (ne : ks ≠ []) (narrow : ks.length < 65536) (width : Width c.keyWidth ks)
    (arity : ps.length = ks.length + 1) (valid : PageLog.childrenValid ps)
    (ran : Successful c old ps ks sums) :
    (∀ i, i < ks.length → Wrote c old ps ks sums i) ∧
    Pass (branchChecks c ks) := by
  cases dichotomy grant ne narrow width arity valid sums with
  | inl done => exact ⟨done.writes, done.pass⟩
  | inr stopped =>
    let ⟨_, h⟩ := stopped
    exact False.elim (h.noSuccess ran)

theorem ofCalls (grant : Buffer c p old (size c.keyWidth ks))
    (ne : ks ≠ []) (narrow : ks.length < 65536) (width : Width c.keyWidth ks)
    (arity : ps.length = ks.length + 1) (valid : PageLog.childrenValid ps)
    (calls : PageLog.BranchCalls c old ps ks sums) :
    Complete c old ps ks sums := by
  cases dichotomy grant ne narrow width arity valid sums with
  | inl done => exact done
  | inr stopped =>
    let ⟨_, h⟩ := stopped
    exact False.elim (h.noCalls calls)

end BranchCast
