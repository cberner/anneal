-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanSeek

namespace Scan
open Spec

variable {w : World} {c : Config} {cmp : Compare} {a b : Endpoint Bytes}
variable {t : View} {h : Nat} {x y z : Bytes}

private theorem chain (ord : KeyOrder c cmp)
    (left : x = y ∨ c.lt x y) (right : y = z ∨ c.lt y z) :
    x = z ∨ c.lt x z := by
  cases left with
  | inl eq => rw [eq]; exact right
  | inr lt =>
    cases right with
    | inl eq => rw [← eq]; exact .inr lt
    | inr more => exact .inr (ord.trans _ _ _ lt more)

private theorem admitted (ord : KeyOrder c cmp) (lo : matchesLower c x a)
    (hi : matchesUpper c x b) : inverted cmp a b = false := by
  cases a with
  | unbounded => rfl
  | included l =>
    cases b with
    | unbounded => rfl
    | included u =>
      cases chain ord (x := l) (y := x) (z := u) lo hi with
      | inl eq => rw [inverted, (ord.equal _ _).mpr eq]; rfl
      | inr lt => rw [inverted, (ord.less _ _).mpr lt]; rfl
    | excluded u =>
      have step : c.lt l u := by
        cases lo with
        | inl eq => rw [eq]; exact hi
        | inr lt => exact ord.trans _ _ _ lt hi
      rw [inverted, (ord.less _ _).mpr step]; rfl
  | excluded l =>
    cases b with
    | unbounded => rfl
    | included u =>
      have step : c.lt l u := by
        cases hi with
        | inl eq => rw [← eq]; exact lo
        | inr lt => exact ord.trans _ _ _ lo lt
      rw [inverted, (ord.less _ _).mpr step]; rfl
    | excluded u =>
      rw [inverted, (ord.less l u).mpr (ord.trans l x u lo hi)]; rfl

theorem empty_of_inverted (ord : KeyOrder c cmp) (law : ScanLaw c cmp t)
    (bad : inverted cmp a b = true) :
    forward cmp (lower a) (upper b) t.rows = [] := by
  cases eq : forward cmp (lower a) (upper b) t.rows with
  | nil => rfl
  | cons e rest =>
    have mem := (law a b).2.2 e.1 e.2
    rw [eq] at mem
    have ok := (mem.mp (.head _)).2
    rw [admitted ord ok.1 ok.2] at bad
    cases bad

private theorem prior (ord : KeyOrder c cmp) (ok : inverted cmp a b = false)
    (e : Entry) (before : earlier cmp e (lower a) = true) :
    earlier cmp e (upper b) = true := by
  have equal : ∀ k, earlier cmp e (.afterKey k) = true ↔ e.1 = k ∨ c.lt e.1 k := by
    intro k
    rw [← ord.equal, ← ord.less]
    dsimp only [earlier]
    cases cmp e.1 k <;> simp
  have less : ∀ k, earlier cmp e (.before k) = true ↔ c.lt e.1 k := by
    intro k
    rw [← ord.less]
    dsimp only [earlier]
    cases cmp e.1 k <;> simp
  have strict : ∀ l u, isGe (cmp l u) = false → c.lt l u := by
    intro l u
    rw [← ord.less]
    cases cmp l u <;> simp [isGe, isLt]
  cases a with
  | unbounded => cases before
  | included l =>
    have lt := (less l).mp before
    cases b with
    | unbounded => rfl
    | included u =>
      have bound : l = u ∨ c.lt l u := by
        rw [← ord.equal, ← ord.less]
        rw [inverted] at ok
        cases eq : cmp l u with
        | less => exact .inr rfl
        | equal => exact .inl rfl
        | greater => rw [eq] at ok; cases ok
      exact (equal _).mpr (chain ord (.inr lt) bound)
    | excluded u =>
      exact (less _).mpr (ord.trans _ _ _ lt (strict l u ok))
  | excluded l =>
    have step : ∀ u, isGe (cmp l u) = false → c.lt e.1 u := by
      intro u cmpLt
      cases (equal l).mp before with
      | inl same => rw [same]; exact strict _ _ cmpLt
      | inr lt => exact ord.trans _ _ _ lt (strict _ _ cmpLt)
    cases b with
    | unbounded => rfl
    | included u => exact (equal _).mpr (.inr (step _ ok))
    | excluded u => exact (less _).mpr (step _ ok)

private theorem segment {l r xs : List Entry}
    (front : Cut cmp (lower a) l (xs ++ r))
    (back : Cut cmp (upper b) (l ++ xs) r) :
    forward cmp (lower a) (upper b) (l ++ xs ++ r) = xs := by
  have pass : ∀ e, e ∈ xs → earlier cmp e (upper b) = true :=
    fun e he => back.1 e (List.mem_append_right _ he)
  have tail : List.takeWhile (fun e => earlier cmp e (upper b)) r = [] := by
    cases r with
    | nil => rfl
    | cons e r => simp only [List.takeWhile_cons, back.2 e (.head _), Bool.false_eq_true,
        ↓reduceIte]
  have rest : List.dropWhile (fun e => earlier cmp e (lower a)) (xs ++ r) = xs ++ r := by
    have after := front.2
    generalize xs ++ r = zs at after ⊢
    cases zs with
    | nil => rfl
    | cons e zs => simp only [List.dropWhile_cons, after e (.head _), Bool.false_eq_true,
        ↓reduceIte]
  rw [forward, List.append_assoc, dropPrefix front.1,
    rest, takePrefix pass, tail, List.append_nil]

theorem initial (ord : KeyOrder w.cfg w.cmp)
    (route : Routing w.cfg w.cmp w.search)
    (tree : WellFormedTree w.cfg w.store h t)
    (ok : inverted w.cmp a b = false) :
    Window w.cfg w.store w.cmp h t a b .pending .pending
      (forward w.cmp (lower a) (upper b) t.rows) := by
  let ⟨l, rest, _, first, front, _⟩ := seek ord route tree (lower a)
  let ⟨pre, r, _, last, back, _⟩ := seek ord route tree (upper b)
  have split : ∃ xs, rest = xs ++ r ∧ pre = l ++ xs := by
    cases between (front.rows.symm.trans back.rows) with
    | inl before =>
      let ⟨xs, left, right⟩ := before
      exact ⟨xs, right, left⟩
    | inr after =>
      let ⟨xs, left, right⟩ := after
      subst l
      subst r
      cases xs with
      | nil => exact ⟨[], rfl, by simp⟩
      | cons e xs =>
        have lo := first.1 e (List.mem_append_right _ (.head _))
        have hi := last.2 e (.head _)
        rw [prior ord ok e lo] at hi
        cases hi
  let ⟨xs, one, two⟩ := split
  subst rest
  subst pre
  have eq := back.rows
  rw [eq, segment first last]
  exact ⟨l, r, eq, first, last⟩

end Scan
