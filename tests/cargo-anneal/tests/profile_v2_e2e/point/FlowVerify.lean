-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FlowSpec

namespace Point
open Dispatch Trusted.MirAst

private theorem restore {b mask out pc s es}
    (path : Run b out pc (retain mask pc s) es) : Run b out pc s es := by
  unfold retain at path
  cases h : mask pc with
  | none => rw [h] at path; exact path
  | some live => rw [h] at path; exact .trim live path

theorem Flow.path {b mask out pc s es} (flow : Flow b mask out pc s es) :
    Run b out pc s es := by
  induction flow with
  | done step result => exact .done step result
  | tick step turn _ ih =>
    have next := restore ih
    cases turn with
    | jump => exact .jump step next
    | check test => exact .check step test next
    | yes test => exact .yes step test next
    | no test => exact .no step test next
    | call => exact .call step next
    | mapped => exact .mapped step next
    | more test => exact .more step test next

theorem Allowed.append {ask xs ys} (left : Allowed ask xs)
    (right : Allowed ask ys) : Allowed ask (xs ++ ys) := by
  induction left with
  | nil => exact right
  | cons h _ ih => exact .cons h ih

-- Agree on the next program counter and registers, without equating
-- the as-yet unexamined suffixes of the two traces.
private theorem uniqueTurn {t exit pc u es rest pc' u' es' rest' ask}
    (det : Functional ask)
    (first : Turn t exit pc u es rest)
    (second : Turn t exit pc' u' es' rest')
    (a : Allowed ask es) (b : Allowed ask es') :
    pc = pc' ∧ u = u' ∧ Allowed ask rest ∧ Allowed ask rest' := by
  cases first with
  | jump => cases second; exact ⟨rfl, rfl, a, b⟩
  | check => cases second; exact ⟨rfl, rfl, a, b⟩
  | more => cases second; exact ⟨rfl, rfl, a, b⟩
  | yes h =>
    cases second with
    | yes => exact ⟨rfl, rfl, a, b⟩
    | no bad => exact False.elim (bad h)
  | no h =>
    cases second with
    | yes bad => exact False.elim (h bad)
    | no => exact ⟨rfl, rfl, a, b⟩
  | call =>
    cases second
    cases a with
    | cons x xs =>
      cases b with
      | cons y ys =>
        cases det _ _ _ _ x y
        exact ⟨rfl, rfl, xs, ys⟩
  | mapped =>
    cases second
    cases a with
    | cons x xs =>
      cases b with
      | cons y ys =>
        cases det _ _ _ _ x y
        exact ⟨rfl, rfl, xs, ys⟩

private theorem uniqueFlow {ask b mask x pc s es y es'}
    (det : Functional ask) (first : Flow b mask x pc s es) (a : Allowed ask es)
    (second : Flow b mask y pc s es') (d : Allowed ask es') : x = y := by
  induction first generalizing y es' with
  | done h result =>
    cases second with
    | done k other => rw [h] at k; cases k; exact result.symm.trans other
    | tick k turn => rw [h] at k; cases k; cases turn
  | tick h turn _ ih =>
    cases second with
    | done k => rw [k] at h; cases h; cases turn
    | tick k next tail =>
      rw [h] at k
      cases k
      let ⟨pos, regs, left, right⟩ := uniqueTurn det turn next a d
      cases pos
      cases regs
      exact ih left tail right

theorem Full.unique {ask b mask args x y} (det : Functional ask)
    (first : Full ask b mask args x) (second : Full ask b mask args y) : x = y := by
  let ⟨_, path, a⟩ := first
  let ⟨_, path', d⟩ := second
  exact uniqueFlow det path a path' d

theorem Functional.bindBody {ask other} (inner : Functional ask)
    (outer : Functional other) (id b mask) :
    Functional (install id b mask ask other) := by
  intro slot args a b x y
  unfold Point.install at x y
  cases Nat.decEq slot id with
  | isTrue h =>
    rw [ite_eq_left h] at x y
    exact Full.unique inner x y
  | isFalse h =>
    rw [ite_eq_right h] at x y
    exact outer _ _ _ _ x y

end Point
