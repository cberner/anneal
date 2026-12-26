-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CastStart
import BranchCast

namespace CastPath
open Spec PageLog TreeFlow TreeFlow.Proposal
open Trusted.MirAst Trusted.MirSemantics

def BranchReturn (prog : Program) (c : Config) (old : Bytes) (ks : List Bytes) :=
  CastStart.Returned prog [PageInput.view old, word ks.length,
    PageInput.width c.keyWidth] old

def BranchRun (prog : Program) (c : Config) (old : Bytes) (ps : List Page)
    (ks : List Bytes) (sums : BranchBuild.Checksums) :=
  BranchReturn prog c old ks ∧ BranchCast.Successful c old ps ks sums

def BranchStop (c : Config) (old : Bytes) (ps : List Page)
    (ks : List Bytes) (sums : BranchBuild.Checksums) :=
  65536 ≤ ks.length ∨
    (ks.length < 65536 ∧ ∃ i, BranchCast.FirstFailure c old ps ks sums i)

-- Successful entry, first-child write and separator calls suffice.
-- Nothing in the observation requires a valid final page or table.
theorem branch {prog : Program} {c : Config} {d : Directory} {p : Page}
    {old : Bytes} {ps : List Page} {ks : List Bytes} {sums : BranchBuild.Checksums}
    (spec : BranchNew.specs.property prog) (support : Supported c)
    (grant : Input c d p (.buildBranch old ps ks sums)) :
    CastStart.Branch c old ks ∧
    ((Ready c d p (.buildBranch old ps ks sums) ∧
      BranchRun prog c old ps ks sums ∧ BranchCast.Complete c old ps ks sums) ∨
     (¬Ready c d p (.buildBranch old ps ks sums) ∧
      ¬BranchRun prog c old ps ks sums ∧ BranchStop c old ps ks sums)) := by
  obtain ⟨free, buf, ne, count, arity, valid, width⟩ := grant
  have start := CastStart.branch support ne count buf
  have ctor : BranchReturn prog c old ks ↔ ks.length < 65536 :=
    CastStart.returned (start prog spec)
  refine ⟨start, ?_⟩
  cases Nat.lt_or_ge ks.length 65536 with
  | inr over =>
    have bad := Nat.not_lt_of_ge over
    exact .inr ⟨fun h => bad (Nat.lt_succ_of_le h.2.2.2.1),
      fun h => bad (ctor.mp h.1), .inl over⟩
  | inl small =>
    have casts := (Narrow.branch c ks ne count (Narrow.capacity buf)).2.2.1
    cases BranchCast.dichotomy buf ne small width arity valid sums with
    | inl done =>
      obtain ⟨n, ends⟩ := casts.mp done.pass
      exact .inl ⟨⟨free, buf, ne, n, arity, valid, width, ends⟩,
        ⟨ctor.mpr small, done.series⟩, done⟩
    | inr stopped =>
      obtain ⟨i, bad⟩ := stopped
      exact .inr ⟨fun h => bad.denied (casts.mpr ⟨h.2.2.2.1, h.2.2.2.2.2.2.2⟩),
        fun h => bad.noSuccess h.2, .inr ⟨small, i, bad⟩⟩

-- The two-separator size witness in PageLog.endBoundary also has
-- operational consequences. The first variable end fits. One byte
-- on the second key decides whether its conversion aborts.
theorem lastByte {c : Config} {p : Page} {old x y : Bytes}
    {ps : List Page} (sums : BranchBuild.Checksums)
    (variableWidth : c.keyWidth = none)
    (grant : BuilderBudget.Buffer c p old (BranchBuild.size c.keyWidth [x, y]))
    (arity : ps.length = 3) (valid : childrenValid ps)
    (left : x.length = 2147483604) :
    (y.length = 2147483603 → BranchCast.Complete c old ps [x, y] sums) ∧
    (y.length = 2147483604 → BranchCast.FirstFailure c old ps [x, y] sums 1) := by
  have width : BuilderBudget.Width c.keyWidth [x, y] := by
    rw [variableWidth]
    exact fun _ _ _ h => nomatch h
  have initial : BranchBuild.keyAt c.keyWidth [x, y] 1 < 4294967296 := by
    rw [variableWidth]
    change 88 + (x ++ []).length < _
    rw [List.append_nil, left]
    decide
  have last : BranchBuild.keyAt c.keyWidth [x, y] 2 = 88 + (2147483604 + y.length) := by
    rw [variableWidth]
    change 88 + (x ++ (y ++ [])).length = _
    rw [List.append_nil, List.length_append, left]
  cases BranchCast.dichotomy grant (List.cons_ne_nil _ _) (by decide : 2 < 65536)
      width
      arity valid sums with
  | inl done =>
    refine ⟨fun _ => done, ?_⟩
    intro large
    have bound := ((done.writes 1 (by decide : 1 < 2)).1 variableWidth).1
    rw [last, large] at bound
    exact False.elim (Nat.lt_irrefl _ bound)
  | inr stop =>
    obtain ⟨i, fail⟩ := stop
    obtain ⟨_, _, _, _, _, bad⟩ := fail.call
    have large := bad.2.1
    have eq : i = 1 := by
      cases i with
      | zero => exact False.elim (Nat.not_lt_of_ge large initial)
      | succ i =>
        have le : i ≤ 0 := Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ fail.index)
        rw [Nat.eq_zero_of_le_zero le]
    subst i
    refine ⟨?_, fun _ => fail⟩
    intro small
    rw [last, small] at large
    exact False.elim (Nat.not_succ_le_self _ large)

end CastPath
