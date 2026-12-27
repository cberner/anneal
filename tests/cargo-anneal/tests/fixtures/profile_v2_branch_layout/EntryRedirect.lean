-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryFinalize
import RedirectEqual

namespace Direct.Repair
open Spec Dispatch TreeFlow PlanDelete

private def saved (r : Redirect) :=
  [(1, helper r.a.c), (2, r.a.old), (3, .word r.i), (4, num r.child),
   (5, r.a.rd), (9, num r.a.p), (11, num r.before),
   (15, .word (r.a.sum r.i).toNat), (85, .word 1)]

private def decision (r : Redirect) :=
  Dispatch.pack (saved r ++ [(20, .test (r.child = r.before))])

private theorem check (b : Bool) (r : Redirect) {post stop es}
    (next : Dispatch.Path (redirect b) post stop 8 (decision r) es) :
    Dispatch.Path (redirect b) post stop 0 (init r.args)
      (compare b r ++ es) := by
  cases b <;> refine .call rfl (.call rfl (.call rfl (.call rfl
    (.jump rfl (.call rfl (.jump rfl (.call rfl
    (.trim [1, 2, 3, 4, 5, 9, 11, 15, 85, 20] ?_))))))))
  all_goals exact next

private theorem changed (b : Bool) (r : Redirect) {post stop es}
    (h : r.same = false)
    (next : Dispatch.Path (redirect b) post stop 13 (Dispatch.pack (saved r)) es) :
    Dispatch.Path (redirect b) post stop 0 (init r.args)
      (compare b r ++ es) := by
  apply check
  rcases comparePages r.child r.before with ptr | ptr
  · have dirty : (r.a.sum r.i).toNat ≠ 999 := fun eq => by
      have same := r.skip.mpr ⟨ptr, eq⟩
      rw [h] at same
      contradiction
    cases b <;> refine .yes rfl ptr (.no rfl dirty (.jump rfl
      (.trim [1, 2, 3, 4, 5, 9, 11, 15, 85] ?_)))
    all_goals exact next
  · cases b <;> refine .no rfl ptr (.jump rfl
      (.trim [1, 2, 3, 4, 5, 9, 11, 15, 85] ?_))
    all_goals exact next

theorem replaced (b : Bool) (r : Redirect) (own : Bool) :
    Replace b r own := by
  unfold Replace Redirect.answer Redirect.returned Redirect.copied
  cases h : r.same with
  | true =>
    obtain ⟨ptr, sum⟩ := r.skip.mp h
    refine check b r ?_
    cases b <;> exact .yes rfl ptr (.yes rfl sum
      (.jump rfl (.jump rfl (.call rfl (.done rfl rfl)))))
  | false =>
    cases own with
    | true =>
      refine changed b r h ?_
      cases b <;> exact .call rfl (.jump rfl (.call rfl (.call rfl (.jump rfl (
          .jump rfl (.jump rfl (.call rfl (.call rfl (.call rfl (
          .call rfl (.jump rfl (.jump rfl (.done rfl rfl)))))))))))))
    | false =>
      refine changed b r h ?_
      cases b <;> refine .call rfl (.jump rfl
        (.cut ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, ?_⟩))
      all_goals
        exact .call rfl (.call rfl (.call rfl (.call rfl (.call rfl (
          .call rfl (.jump rfl (.jump rfl (.jump rfl (.call rfl (
          .call rfl (.jump rfl (.jump rfl (.call rfl (.done rfl rfl))))))))))))))

end Direct.Repair
