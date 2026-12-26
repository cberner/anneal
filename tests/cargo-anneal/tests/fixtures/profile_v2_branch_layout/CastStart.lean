-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RouteLink

namespace CastStart
open Spec TreeFlow PageLog BuilderBudget
open Trusted.MirAst Trusted.MirSemantics PageInput

-- The success observation names no output bytes.
def Returned (prog : Program) (args : List Val) (old : Bytes) :=
  ∃ out, BehaviorV2 (entryProgForBody prog 0)
    ⟨args, PageInput.supplied .mut old⟩ (.returned out)

-- Check the constructor on the actual count before examining any
-- offsets. Only successful construction starts the append sequence.
def Call (prog : Program) (args : List Val) (old : Bytes)
    (result : TerminalOut) :=
  let q : Query := ⟨args, PageInput.supplied .mut old⟩
  ∃ b, Trusted.MirSemantics.getElem? prog.bodies 0 = some b ∧
    ValidEntryArgsV2 b q ∧ Exact prog 0 q result

noncomputable def result (old : Bytes) (tag : BitVec 8) (count : Nat)
    (initial : Val) (page : Bytes) :=
  if count < 65536 then TerminalOut.returned ⟨initial, PageInput.supplied .mut page⟩
  else .aborted (PageInput.supplied .mut (tag :: old.drop 1))

theorem returned {prog : Program} {args : List Val} {old page : Bytes}
    {tag : BitVec 8} {n : Nat} {init : Val}
    (call : Call prog args old (result old tag n init page)) :
    Returned prog args old ↔ n < 65536 := by
  obtain ⟨_, _, _, exactRun⟩ := call
  unfold result at exactRun
  constructor
  · intro done
    obtain ⟨out, ran⟩ := done
    apply Nat.lt_of_not_ge
    intro large
    have same := exactRun.2.2.2 _ ran
    rw [ite_eq_right (Nat.not_lt_of_ge large)] at same
    cases same
  · intro small
    rw [ite_eq_left small] at exactRun
    exact ⟨_, exactRun.1⟩

def Leaf (c : Config) (old : Bytes) (xs : List Entry) :=
  let v := view old
  let k := width c.keyWidth
  let w := width c.valueWidth
  let n := word xs.length
  let budget := word (xs.map Prod.fst).flatten.length
  let init := LeafNew.initial v k w n budget
  ∀ prog, LeafNew.specs.property prog →
    Call prog [v, n, k, w, budget] old
      (result old 1 xs.length init ((layout c xs).new old).page)

def Branch (c : Config) (old : Bytes) (ks : List Bytes) :=
  let v := view old
  let k := width c.keyWidth
  let n := word ks.length
  let init := BranchNew.initial v k n
  ∀ prog, BranchNew.specs.property prog →
    Call prog [v, n, k] old
      (result old 2 ks.length init (BranchBuild.newPage false c.keyWidth ks.length old))

private theorem head {old : Bytes} (min : 4 ≤ old.length) :
    ∃ a b x y tail, old = [a, b, x, y] ++ tail := by
  match old with
  | a :: b :: x :: y :: tail => exact ⟨a, b, x, y, tail, rfl⟩
  | [] => cases min
  | [_] => exact False.elim (Nat.not_le_of_gt (by decide : 1 < 4) min)
  | [_, _] => exact False.elim (Nat.not_le_of_gt (by decide : 2 < 4) min)
  | [_, _, _] => exact False.elim (Nat.not_le_of_gt (by decide : 3 < 4) min)

variable {c : Config} {p : Page} {old : Bytes}

theorem leaf {xs : List Entry} (support : Supported c) (count : xs.length < 2^64)
    (grant : Buffer c p old (leafSize c xs)) : Leaf c old xs := by
  have min : 4 ≤ old.length := Nat.le_trans (Nat.le_trans
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    (Nat.le_add_right _ _)) grant.room
  have size := Nat.lt_trans (Nat.lt_of_le_of_lt grant.room grant.slice)
    (by decide : 2^63 < 2^64)
  have budget : (xs.map Prod.fst).flatten.length < 2^64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)) size
  unfold Leaf
  dsimp only
  intro prog spec
  obtain ⟨_, ⟨b, found, _⟩, header, _, _, _, _, abort⟩ := spec
  refine ⟨b, found, ?_⟩
  unfold result
  cases Nat.lt_or_ge xs.length 65536 with
  | inr over =>
    rw [ite_eq_right (Nat.not_lt_of_ge over)]
    exact abort b found old _ _ _ _ min grant.slice over count
      support.2.1 support.2.2 budget
  | inl ok =>
    rw [ite_eq_left ok]
    obtain ⟨a, pad, x, y, tail, rfl⟩ := head min
    have small := grant.slice
    rw [List.length_append] at small
    obtain ⟨_, valid, run, _⟩ := header b found a pad x y tail _ _ _ _
      small ok support.2.1 support.2.2 budget
    exact ⟨valid, run⟩

theorem branch {ks : List Bytes} (support : Supported c) (ne : ks ≠ [])
    (count : ks.length < 2^64)
    (grant : Buffer c p old (BranchBuild.size c.keyWidth ks)) : Branch c old ks := by
  have min : 4 ≤ old.length := Nat.le_trans (by decide : 4 ≤ 8)
    (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_add_right _ _)) (Nat.le_add_right _ _)) grant.room)
  unfold Branch
  dsimp only
  intro prog spec
  obtain ⟨_, ⟨b, found, _⟩, header, _, _, _, _, _, _, _, abort⟩ := spec
  refine ⟨b, found, ?_⟩
  unfold result
  cases Nat.lt_or_ge ks.length 65536 with
  | inr over =>
    rw [ite_eq_right (Nat.not_lt_of_ge over)]
    exact abort b found old _ _ min grant.slice over count support.2.1
  | inl ok =>
    rw [ite_eq_left ok]
    obtain ⟨a, pad, x, y, tail, rfl⟩ := head min
    have small := grant.slice
    rw [List.length_append] at small
    obtain ⟨_, valid, run, _⟩ := header b found a pad x y tail _ _ small
      (List.length_pos_iff.mpr ne) ok support.2.1
    exact ⟨valid, run⟩

end CastStart
