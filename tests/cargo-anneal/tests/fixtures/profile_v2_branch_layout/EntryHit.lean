-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryPlan
import EntryGuards
import LeafEditProofs

namespace Direct.CutPath
open Spec Dispatch TreeFlow PlanDelete PageLog

private def Choice (prior : Data) (b : Bool) (s : Single) (allow own : Bool) (d : Disposition) :=
  let start := pack [(1, helper s.c), (2, s.a.old), (3, .word s.i),
    (4, boolean false), (5, boolean allow), (6, s.a.rd), (18, s.a.result d),
    (27, boolean own)]
  Route prior b s allow own d 10 start (decision prior b s allow own d)

private theorem slow (prior : Data) (b : Bool) (s : Single) (allow own : Bool) (d : Disposition)
    (off : Cut.fast allow own d = false) : Choice prior b s allow own d := by
  unfold Choice Route decision Cut.completed
  rw [off]
  cases allow with
  | false =>
    cases b <;> refine .jump rfl (.trim [1, 2, 3, 4, 6, 18, 27] ?_)
    · exact moved prior false s own d
    · exact moved prior true s own d
  | true =>
    cases own with
    | false =>
      cases b <;> refine .jump rfl (.jump rfl
        (.trim [1, 2, 3, 4, 6, 18, 27] ?_))
      · exact moved prior false s false d
      · exact moved prior true s false d
    | true =>
      have skip : tag d ≠ 2 := by
        cases d
        · decide
        · decide
        · contradiction
      cases b <;> refine .jump rfl (.jump rfl (.call rfl (.no rfl skip
        (.jump rfl (.trim [1, 2, 3, 4, 6, 18, 27] ?_)))))
      · exact moved prior false s true d
      · exact moved prior true s true d

-- Only an uncommitted page with an explicit in-place grant can
-- become mutable. The previous shared handle is dropped first.
private theorem fast (prior : Data) (b : Bool) (s : Single) (bounds : s.start ≤ s.stop) :
    Choice prior b s true true .rebuild := by
  have pos := Nat.not_lt_of_ge bounds
  cases b <;> refine .jump rfl (.jump rfl (.call rfl (.yes rfl rfl
    (.call rfl (.jump rfl (.jump rfl (.jump rfl
    (.trim [1, 2, 3, 39, 40, 45] ?_))))))))
  all_goals
    exact .call rfl (.call rfl (.call rfl (.jump rfl (.jump rfl (
      .jump rfl (.check rfl pos (.call rfl (.call rfl (.jump rfl (
      .jump rfl (.jump rfl (.jump rfl (.done rfl rfl)))))))))))))

private theorem choose (prior : Data) (b : Bool) (s : Single) (allow own : Bool)
    (d : Disposition) (bounds : s.start ≤ s.stop) :
    Choice prior b s allow own d := by
  cases off : Cut.fast allow own d with
  | false => exact slow prior _ _ _ _ _ off
  | true =>
    cases d
    · contradiction
    · contradiction
    · let ⟨left, right⟩ := (Bool.and_eq_true _ _).mp off
      rw [left, right]
      exact fast prior b s bounds

theorem hitWith (prior : Data) (b : Bool) (s : Single) (allow own : Bool)
    (hi : s.i < s.a.n) (bounds : s.start ≤ s.stop) : HitWith prior b s allow own := by
  refine ⟨planned b s.a, fun _ _ => built b s.a, ?_⟩
  cases b <;> refine .call rfl (.call rfl (.call rfl (.call rfl (.call rfl
    (.yes rfl hi (.call rfl (.call rfl (.call rfl
    (.trim [1, 2, 3, 4, 5, 6, 18, 27] ?_)))))))))
  · exact choose prior false s allow own _ bounds
  · exact choose prior true s allow own _ bounds

theorem hit (b : Bool) (s : Single) (allow own : Bool)
    (hi : s.i < s.a.n) (bounds : s.start ≤ s.stop) : Hit b s allow own :=
  hitWith (guard 11) b s allow own hi bounds

theorem foundFor (byte : Bool) {c : Config} {db : Directory} {s : Store}
    (base : Present c s db) (allow : Bool) (t : Driver.Search)
    (op : t.Open db s true) : FoundFor byte c allow t := by
  induction t with
  | stop p bs xs i q own =>
    obtain ⟨atPage, saved, _, slot⟩ := op
    have valid : leaf c s p xs := base p _ atPage
    have bound := slot rfl
    have length := (LeafEdit.positions valid saved).1
    have index : i < LeafEdit.count bs := by rw [length]; exact bound
    let ⟨_, _, span, _⟩ := LeafEdit.cuts_le valid saved (Nat.le_succ i) index
    exact hit _ _ _ _ index span
  | frame p bs ps ks i child after ih => exact ih op.2.2.2.1

theorem found {c : Config} {db : Directory} {s : Store}
    (base : Present c s db) (allow : Bool) (t : Driver.Search)
    (op : t.Open db s true) : FoundOn c allow t :=
  foundFor _ base allow t op

end Direct.CutPath
