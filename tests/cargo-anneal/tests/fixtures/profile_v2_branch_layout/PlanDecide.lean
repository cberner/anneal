-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PlanQuerySpec
import Init.Data.List.Lemmas
import LeafEditProofs
import PageBase

namespace PlanDelete
open Spec Dispatch LeafErase PageLog LeafEdit PlanMir

variable {c : Config} {page : Bytes} {ids : List Nat}

def scan (c : Config) (page : Bytes) (ids tail : List Nat) (sofar : Nat) :=
  pack [(1, view c page), (2, indices ids), (3, .word sofar), (7, indices tail)]

theorem finish (c : Config) (page : Bytes)
    (len : ids.length ≤ count page)
    {x : Nat} (le : x ≤ columnBytes c page) :
    Run body_1 (retained (count page - ids.length) (columnBytes c page - x))
      2 (scan c page ids [] x) (rangeEvents c page []) := by
  have n : (ids.map Data.word).length = ids.length := List.length_map _
  have fits := Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_eq n) len)
  have total := Nat.not_lt_of_ge le
  refine .jump rfl (.jump rfl (.call rfl (.jump rfl (.check rfl fits (.call rfl (.call rfl (.check rfl total (.done rfl ?_))))))))
  change retained (count page - (ids.map Data.word).length) _ = _
  rw [n]
  rfl

theorem scanAll (c : Config) (page : Bytes) (ids : List Nat)
    (len : ids.length ≤ count page) (small : count page < 2 ^ 64)
    (fits : columnBytes c page < 2 ^ 64) (tail : List Nat)
    (legal : ∀ i, i ∈ tail → i < count page)
    (x : Nat) (le : x + amount c page tail ≤ columnBytes c page) :
    Run body_1 (retained (count page - ids.length)
        (columnBytes c page - (x + amount c page tail)))
      2 (scan c page ids tail x) (rangeEvents c page tail) := by
  induction tail generalizing x with
  | nil => exact finish c page len le
  | cons i tail ih =>
    have idx : i + 1 ≤ count page := legal i (.head _)
    have inc := Nat.not_le_of_gt (Nat.lt_of_le_of_lt idx small)
    change x + (pair c page i (i + 1) + amount c page tail) ≤ _ at le
    rw [← Nat.add_assoc] at le
    have fit := Nat.not_le_of_gt (Nat.lt_of_le_of_lt
      (Nat.le_add_right _ _) (Nat.lt_of_le_of_lt le fits))
    have next := ih (fun j mem => legal _ (.tail _ mem)) _ le
    change Run _ (retained _ (columnBytes c page -
      (x + (pair c page i (i + 1) + amount c page tail)))) _ _ _
    rw [← Nat.add_assoc]
    refine .jump rfl (.jump rfl (.check rfl inc (.call rfl (.check rfl fit (.jump rfl (.trim [1, 2, 3, 7] ?_))))))
    exact next

end PlanDelete

namespace PlanDelete
open Spec Dispatch LeafErase PageLog LeafEdit PlanMir

theorem shared : ToPlan := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem charge (c : Config) (n bytes : Nat)
    (ok : keyStart c n + bytes < 2 ^ 64) : Threshold c n bytes := by
  refine ⟨?_, .done rfl rfl, .call rfl (.check rfl (by decide) (.done rfl rfl))⟩
  have left {x y : Nat} (h : x + y < 2 ^ 64) : x < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h
  have right {x y : Nat} (h : x + y < 2 ^ 64) : y < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h
  unfold keyStart offsetBytes at ok
  unfold budget keyStart offsetBytes
  cases hk : c.keyWidth <;> cases hv : c.valueWidth <;>
    rw [hk, hv] at ok
  · rw [Nat.mul_comm 4] at ok ⊢
    have a := left ok
    have b := left a
    have m := Nat.not_le_of_gt (right b)
    have x := Nat.not_le_of_gt b
    have y := Nat.not_le_of_gt a
    have z := Nat.not_le_of_gt ok
    exact .jump rfl (.jump rfl (.jump rfl (.check rfl m (.check rfl x (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.check rfl m (.check rfl y (.jump rfl (.check rfl z (.done rfl rfl)))))))))))))
  · rw [Nat.mul_comm 4] at ok ⊢
    have b := left (left ok)
    have m := Nat.not_le_of_gt (right b)
    have x := Nat.not_le_of_gt b
    have z := Nat.not_le_of_gt ok
    exact .jump rfl (.jump rfl (.jump rfl (.check rfl m (.check rfl x (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.check rfl z (.done rfl rfl))))))))))
  · rw [Nat.mul_comm 4] at ok ⊢
    have a := left ok
    have m := Nat.not_le_of_gt (right a)
    have y := Nat.not_le_of_gt a
    have z := Nat.not_le_of_gt ok
    exact .jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.check rfl m (.check rfl y (.jump rfl (.check rfl z (.done rfl rfl))))))))))
  · exact .jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.check rfl (Nat.not_le_of_gt ok) (.done rfl rfl)))))))

variable {c : Config} {s : Store} {p : Page} {xs : List Entry} {page : Bytes}

theorem measured (valid : leaf c s p xs) (saved : s p = some page)
    (small : page.length < 2 ^ 64) {i j : Nat} (lo : i < j)
    (hi : j ≤ count page) : Range c page i j := by
  let ⟨k, sep, v, last, fit⟩ := cuts_le valid saved (Nat.le_of_lt lo) hi
  have bounded : pair c page i j < 2 ^ 64 := by
    have key := Nat.le_trans (Nat.sub_le (keyAt c page j) (keyAt c page i)) sep
    have span := Nat.add_le_add_left key (valueAt c page j - valueAt c page i)
    rw [Nat.sub_add_cancel v] at span
    exact Nat.lt_of_le_of_lt span
      (Nat.lt_of_le_of_lt last (Nat.lt_of_le_of_lt fit small))
  have add := Nat.not_le_of_gt bounded
  have pos : 1 ≤ j := Nat.le_trans (Nat.succ_pos i) lo
  have nonzero := Nat.ne_of_gt pos
  have sub := Nat.not_lt_of_ge pos
  have val := Nat.not_lt_of_ge v
  have key := Nat.not_lt_of_ge k
  exact ⟨.no rfl nonzero (.check rfl sub (.call rfl (.jump rfl (.call rfl (.jump rfl (.check rfl val (.jump rfl (.done rfl rfl)))))))),
    .no rfl nonzero (.check rfl sub (.call rfl (.jump rfl (.call rfl (.jump rfl (.check rfl key (.jump rfl (.done rfl rfl)))))))),
    .call rfl (.call rfl (.check rfl add (.done rfl rfl)))⟩

end PlanDelete

namespace PlanDelete
open Spec Dispatch LeafErase PageLog LeafEdit PlanMir

theorem decidePath (c : Config) (n bytes : Nat) (page : Bytes) (ids : List Nat) :
    let args := [view c page, indices ids]
    Run body_0 (planned c n bytes) 0 (init (helper c :: args))
      (.call 1 args (retained n bytes) :: choiceEvents c n bytes) := by
  dsimp only
  unfold planned choiceEvents disposition
  cases Nat.eq_zero_or_pos n with
  | inl empty =>
    rw [ite_eq_left empty, ite_eq_left empty]
    exact .call rfl (.yes rfl empty (.jump rfl (.done rfl rfl)))
  | inr pos =>
    have nonzero := Nat.ne_of_gt pos
    rw [ite_eq_right nonzero, ite_eq_right nonzero]
    cases Nat.lt_or_ge (keyStart c n + bytes) (Nat.div c.pageSize 3) with
    | inl merge =>
      rw [ite_eq_left merge]
      exact .call rfl (.no rfl nonzero (.call rfl (.call rfl (.call rfl (.call rfl (.yes rfl merge (.jump rfl (.jump rfl (.done rfl rfl)))))))))
    | inr rebuild =>
      have keep := Nat.not_lt_of_ge rebuild
      rw [ite_eq_right keep]
      exact .call rfl (.no rfl nonzero (.call rfl (.call rfl (.call rfl (.call rfl (.no rfl keep (.jump rfl (.jump rfl (.done rfl rfl)))))))))

theorem law (pages : PageLog.Law) (deleteLaw : DeleteLaw) : Law := by
  refine ⟨shared, deleteLaw, ?_⟩
  intro c d s p xs page ids support free base entry saved ne legal
  have valid : leaf c s p xs := base _ _ entry
  let ⟨cnt, _, cap, _⟩ := positions valid saved
  let ⟨_, eq, _, short⟩ := leafBuffer support valid
  rw [saved] at eq
  cases eq
  have max : page.length < 2 ^ 64 :=
    Nat.lt_trans short (by decide)
  let ⟨len, le, size, rows, payloadSize, _⟩ :=
    deleteLaw c d s p xs page ids false support free base entry saved ne legal
      (fun h => nomatch h)
  have limit : count page < 2 ^ 64 := by
    rw [cnt]
    exact Nat.lt_trans valid.2.1 (by decide)
  have choice := scanAll c page ids len limit
    (Nat.lt_of_le_of_lt size max) ids (by rw [cnt]; exact legal.2)
    0 (by rw [Nat.zero_add]; exact le)
  rw [Nat.zero_add] at choice
  have live : 0 < count page := by
    rw [cnt]
    exact List.length_pos_iff.mpr valid.1
  let ⟨_, _, same, _, _, reader, _⟩ := pages c d s [] support free base trivial
  change some s = _ at same
  cases same
  refine ⟨reader p _ entry,
    measured valid saved max live (Nat.le_refl _),
    fun i h => measured valid saved max (Nat.lt_succ_self i)
      (by rw [cnt]; exact legal.2 i h), ?_, ?_⟩
  · refine charge _ _ _ ?_
    rw [← rows, ← payloadSize]
    have countLe := Nat.sub_le (count page) ids.length
    rw [cnt] at countLe
    have pointers (fixed : Bool) :
        offsetBytes (xs.length - ids.length) fixed ≤ offsetBytes xs.length fixed := by
      cases fixed
      · exact Nat.mul_le_mul_left _ countLe
      · exact Nat.le_refl _
    rw [cnt, pairBytes valid saved]
    exact Nat.lt_of_le_of_lt
      (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add_left (pointers c.keyWidth.isSome) 4)
        (pointers c.valueWidth.isSome)) (Nat.sub_le (payload xs) _))
      (Nat.lt_of_le_of_lt cap max)
  · rw [← rows, ← payloadSize]
    refine ⟨.jump rfl (.jump rfl (.trim [1, 2, 3, 7] choice)), decidePath _ _ _ _ _⟩

end PlanDelete
