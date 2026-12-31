-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ParkClientSpec
import ParkRelease
import FilterClient
import Init.Data.List.Lemmas
import Init.RCases

namespace TableProgress.Park
open Spec Point TableApi
open Dispatch (Data)
open Filter (Context Policy Trip orient)

variable {c : Config} {a : Flush.Owner} {w : Devices c} {p : Policy}

private theorem returnedLoan (h : Coherent a w p) (u : Context) (d n xs)
    (ok : Supported a w u.range) : Supported a w (Trip u p d n xs).finishAt.range := by
  induction xs generalizing u n with
  | nil =>
    rw [Trip]
    cases p.readFault n <;> exact h.peek n d _ ok
  | cons x xs ih =>
    have seen := h.peek n d _ ok
    rw [Trip]
    cases p.readFault n with
    | some _ => exact seen
    | none =>
      cases p.actionFault n with
      | some _ => exact h.move n d _ _ seen
      | none =>
        cases p.accepts n x
        · exact ih _ (n + 1) (h.move n d false _ seen)
        · exact h.move n d true _ seen

private theorem length (d xs) : (orient d xs).length = xs.length := by
  cases d
  · rfl
  · exact List.length_reverse

private theorem stop (h : Coherent a w p) (ds u n xs) (ok : Supported a w u.range) :
    let last := terminal p ds u n xs
    last.2 ≤ n + xs.length ∧ Supported a w last.1.range := by
  induction ds generalizing u n xs with
  | nil => exact ⟨Nat.le_add_right .., ok⟩
  | cons d ds ih =>
    let t := Trip u p d n (orient d xs)
    have valid := returnedLoan h u d n (orient d xs) ok
    have size : Filter.Bound (orient d xs) t := Filter.bound ..
    obtain ⟨le, rest⟩ := size
    rw [length] at le
    rw [terminal]
    cases eq : t.result with
    | found x =>
      rw [eq] at rest
      have ⟨count, loan⟩ := ih t.finishAt (n + t.tested) (orient d t.remaining) valid
      rw [length, Nat.add_assoc, Nat.add_comm t.tested, rest.2, length] at count
      exact ⟨count, loan⟩
    | fault _ | exhausted => exact ⟨Nat.add_le_add_left le n, valid⟩

private theorem consumer (h : Coherent a w p) (ds u xs) (ok : Supported a w u.range) :
    Consumer a w p ds u xs := by
  obtain ⟨le, loan, s, valid, eq⟩ := stop h ds u 0 xs ok
  rw [Nat.zero_add] at le
  obtain ⟨x, y, mid, last, b, z, front, between, back, after, vm, vz, close, lost, done⟩ :=
    released c (loan.apply a) w valid s
  refine ⟨le, loan, s, mid, last, b, z, x, y, Filter.session .., eq, valid, ?_, between, back,
    after, vm, vz, rfl, lost, ?_, ?_⟩
  · rw [eq]; exact front
  · rw [eq]; exact close
  · have finish := done (terminal p ds u 0 xs).1.predicate .running
    rw [← eq] at finish
    exact finish

theorem extraction : Extraction := by
  intro cfg root pred w p a h x y
  refine ⟨(Filter.law.2.2 p cfg root pred x y).1, ?_⟩
  intro cmp t ds lo hi
  exact consumer h _ _ _ ⟨a.unchanged, ⟨.rest (.quiet (.included lo)), .rest (.quiet (.excluded hi)),
    absent, false⟩, h.initial, rfl⟩

end TableProgress.Park
