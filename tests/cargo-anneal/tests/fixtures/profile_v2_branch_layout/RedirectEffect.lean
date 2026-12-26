-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RedirectEqual
import FlowSequence
import TreeEffect

namespace TreeFlow.Redirect
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

def atSlot (r : Redirect) :=
  pack [(1, helper r.a.c), (2, r.a.old), (3, .word r.i), (4, num r.child),
    (5, r.a.rd), (9, num r.a.p), (11, num r.before),
    (15, .word (r.a.sum r.i).toNat)]

theorem changed (r : Redirect) (own : Bool) (h : r.same = false) :
    Run body_66 (success (r.answer own)) 13 r.atSlot (r.changing own) := by
  unfold answer returned copied
  rw [h]
  cases own
  · exact .call rfl (.jump rfl (.call rfl (.call rfl (.call rfl (.call rfl
      (.call rfl (.call rfl (.jump rfl (.jump rfl (.call rfl (.jump rfl
      (.jump rfl (.done rfl rfl)))))))))))))
  · exact .call rfl (.jump rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl
      (.call rfl (.call rfl (.call rfl (.jump rfl (.jump rfl
      (.done rfl rfl)))))))))))

theorem call (r : Redirect) (own : Bool) : r.Call own := by
  have base (es : List Event)
      (next : Run body_66 (success (r.answer own)) 8
        (pack [(1, helper r.a.c), (2, r.a.old), (3, .word r.i), (4, num r.child),
          (5, r.a.rd), (9, num r.a.p), (11, num r.before),
          (15, .word (r.a.sum r.i).toNat), (20, .test (r.child = r.before))]) es) :
      Trace body_66 r.args (r.checked ++ es) (success (r.answer own)) := by
    refine .call rfl (.call rfl (.call rfl (.call rfl (.jump rfl (.call rfl
      (.jump rfl (.call rfl
      (.trim [1, 2, 3, 4, 5, 9, 11, 15, 20] ?_))))))))
    exact next
  unfold Call events
  cases h : r.same with
  | true =>
    let ⟨ptr, sum⟩ := r.skip.mp h
    refine base _ ?_
    unfold answer returned copied
    rw [h]
    exact .yes rfl ptr (.yes rfl sum (.jump rfl (.jump rfl (.done rfl rfl))))
  | false =>
    refine base _ ?_
    rcases comparePages r.child r.before with ptr | ptr
    · have dirty : (r.a.sum r.i).toNat ≠ 999 := fun eq => by
        have same := r.skip.mpr ⟨ptr, eq⟩
        rw [h] at same
        contradiction
      exact .yes rfl ptr (.no rfl dirty (.jump rfl
        (.trim [1, 2, 3, 4, 5, 9, 11, 15] (r.changed own h))))
    · exact .no rfl ptr (.jump rfl
        (.trim [1, 2, 3, 4, 5, 9, 11, 15] (r.changed own h)))

end TreeFlow.Redirect

namespace TreeFlow
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget

theorem copyBranch {c : Config} {s : Store} {d : Directory} {p q : Page}
    {used old : Bytes} {ps qs : List Page} {ks : List Bytes}
    (valid : branch c s p ps ks used) (children : childrenValid qs)
    (size : qs.length = ps.length) (sums : BranchBuild.Checksums)
    (alloc : Storage c d q old (BranchBuild.size c.keyWidth ks)) :
    Ready c d q (.buildBranch old qs ks sums) := by
  let ⟨ne, keys, n, fit, _, _⟩ := valid
  refine ⟨alloc.1, alloc.2, ne, Nat.le_of_lt_succ keys, size.trans n, children,
    ?_, ?_⟩
  · intro x mem w eq
    rw [eq] at fit
    exact fit x mem
  · intro variableWidth
    rw [variableWidth] at fit ⊢
    exact fit

theorem Redirect.law (pages : PageLog.Law) : Law := by
  intro r d s support free base entry saved pos valid
  have current : Valid r.a.c s r.a.p (.branch r.a.ps r.a.ks) := base _ _ entry
  let ⟨children, _, layout⟩ := current
  let ⟨i, _, same⟩ := currentChild base entry pos
  refine ⟨access pages support free base entry saved, equality _ _,
    r.skip, r.call, ?_⟩
  intro own old storage
  unfold requests returned copied
  cases skip : r.same with
  | true =>
    have h := r.skip.mp skip
    rw [h.1, same]
    exact ⟨verified pages support free base trivial, entry, fun h => nomatch h⟩
  | false =>
    cases own with
    | true =>
      exact ⟨verified pages support free base ⟨⟨entry, i, valid⟩, trivial⟩,
        here _ _ _, fun h => nomatch h⟩
    | false =>
      have alloc := storage (by rw [copied, skip]; rfl)
      have updated : childrenValid (r.a.ps.set r.i r.child) := by
        intro p hp
        cases List.mem_or_eq_of_mem_set hp with
        | inl old => exact children _ old
        | inr eq => exact eq.symm ▸ valid
      have ready := copyBranch layout updated List.length_set r.sums alloc
      exact ⟨verified pages support free base ⟨ready, trivial⟩,
        here _ _ _, fun _ => verified pages support free base
          (freshThenRetire ready alloc.1 entry)⟩

end TreeFlow
