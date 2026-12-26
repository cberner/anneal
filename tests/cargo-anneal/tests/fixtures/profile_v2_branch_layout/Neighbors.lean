-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RepairSpec
import FlowFields
import RootWrites
import RedirectEffect
import NeighborSpec

namespace TreeFlow.Repair
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

theorem updatedCall (r : Redirect) (own : Bool) : updated r own := by
  unfold updated Redirect.answer
  cases h : r.copied own with
  | true =>
    exact .call rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl
      (.call rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl
      (.done rfl rfl)))))))))))
  | false =>
    exact .call rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl
      (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.done rfl rfl))))))))))

theorem redirected (pages : PageLog.Law) : Redirected := by
  intro r d s own old support free base found saved idx good grant
  let ⟨_, _, _, call, ready⟩ := Redirect.law pages _ _ _
    support free base found saved idx good
  let ⟨ok, _, done⟩ := ready own old grant
  refine ⟨updatedCall _ _, call own, ?_⟩
  cases h : r.copied own with
  | true => exact done h
  | false => rw [ite_eq_right (by decide), List.append_nil]; exact ok

theorem finalized (pages : PageLog.Law) : FinalizeLaw := by
  intro c b support fit
  refine ⟨fit, ?_, ?_⟩
  · intro empty
    have size := fit.count
    rw [empty] at size
    let ⟨x, eq⟩ := List.length_eq_one_iff.mp size
    exact ⟨x, eq, Finish.promote x c.pageSize⟩
  intro ne
  let ⟨limit, under, full, _⟩ := Finish.finishBranch pages _ _ support fit ne
  refine ⟨limit, fun small => (under small).1, full, ?_⟩
  intro d s g free base grant
  have ready := Finish.ready support fit ne grant.1 grant.2
  exact ⟨verified pages support free base ⟨ready, trivial⟩, fun _ _ old =>
    verified pages support free base (freshThenRetire ready grant.1.1 old)⟩

theorem valid (pages : PageLog.Law) {p : Parent} {d : Directory} {s : Store}
    (h : p.Live d s) : p.Valid := by
  let ⟨support, free, base, found, saved, index, size⟩ := h
  have branch : PageLog.Valid p.c s p.parent (.branch p.a.ps p.a.ks) :=
    base _ _ found
  let ⟨children, _, ne, limit, len, widths, _⟩ := branch
  refine ⟨access pages support free base found saved, index, ?_, len,
    Nat.le_of_lt_succ limit, children, fun k mem => ⟨?_, size k mem⟩⟩
  · rw [Parent.n, len]
    exact Nat.succ_le_succ (List.length_pos_iff.mpr ne)
  · intro w eq
    rw [eq] at widths
    exact widths _ mem

end TreeFlow.Repair

namespace TreeFlow.Repair
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

variable {p : Parent}

theorem reads (valid : p.Valid) : p.Reads := by
  let ⟨_, _, _, size, _, pages, keys⟩ := valid
  constructor
  · intro i pos
    have h : p.a.ps[i]? = some (p.number i) := by
      unfold Parent.number
      rw [List.getElem?_eq_getElem pos]
      rfl
    exact ⟨h, pages _ (List.mem_of_getElem? h)⟩
  · intro i pos
    rw [size] at pos
    have bound : i < p.a.ks.length := pos
    have h : p.a.ks[i]? = some (p.key i) := by
      unfold Parent.key
      rw [List.getElem?_eq_getElem bound]
      rfl
    exact ⟨h, keys _ (List.mem_of_getElem? h)⟩

theorem adjacent (valid : p.Valid) : p.Adjacent := by
  by_cases first : p.i = 0
  · have next : p.neighbor = 1 := by rw [Parent.neighbor, ite_eq_left first]
    have left : p.low = 0 := by rw [Parent.low, first, next]; rfl
    have right : p.high = 1 := by rw [Parent.high, first, next]; rfl
    exact ⟨valid, next.symm ▸ valid.2.2.1, by rw [left, right],
      .inl ⟨first.trans left.symm, next.trans right.symm⟩,
      right.symm ▸ valid.2.2.1, reads valid⟩
  have prev : p.neighbor + 1 = p.i := by
    rw [Parent.neighbor, ite_eq_right first, Nat.sub_add_cancel (Nat.pos_of_ne_zero first)]
  have lt : p.neighbor < p.i := Nat.le_of_eq prev
  have le := Nat.le_of_lt lt
  have left : p.low = p.neighbor := Nat.min_eq_right le
  have right : p.high = p.i := Nat.max_eq_left le
  exact ⟨valid, Nat.lt_trans lt valid.2.1, by rw [left, right, prev],
    .inr ⟨right.symm, left.symm⟩, right.symm ▸ valid.2.1, reads valid⟩

end TreeFlow.Repair
