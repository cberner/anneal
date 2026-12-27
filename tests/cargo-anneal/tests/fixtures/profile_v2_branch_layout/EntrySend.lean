-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntrySendSpec
import EntrySweep
import Init.Data.List.Lemmas

namespace Direct.Repair
open Spec Dispatch TreeFlow TreeFlow.Repair TreeFlow.RemovePath
open PageLog PlanDelete BuilderBudget

variable {m : Merge} {es : List Event} {i : Nat} {b : Bool}
  {post : Data → Prop} {stop : Resume.Next}

theorem builders (b : Bool) :
    Builders b (if b then ByteProgram.program else WordProgram.program) := by
  cases b <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def decideAt (b : Bool) (m : Merge) (out : Data) :=
  let (pc, id) := match m.job with
    | .leaf .. => (143, 260)
    | .child .. => (246, 447)
    | .group .. => (370, 637)
  Run (repair b) (success out) pc
    (Dispatch.pack (state m (m.p.neighbor + 1) ++ [(id, m.inner)]))

def Delivers (b : Bool) (m : Merge) (calls : List Event) :=
  ∀ out rest, decideAt b m out rest →
    visit b m (fun _ => False)
      (Resume.borrow (repair b)
        (Resume.returned (repair b) (calls ++ rest) (success out))) (before m) []

variable {out : Data}

private theorem one (x : Page) {test : Prop} (no : ¬test)
    (rest : visit b m (fun x => x = success out) (fun _ _ => False)
      (after m) es) :
    decideAt b m out (deliver b m test (.one x) ++ es) := by
  cases m with
  | mk p data job =>
    cases job with
    | leaf bs tag arg removed =>
      cases b <;> refine .call rfl (.no rfl no (
        .call rfl (.jump rfl (.jump rfl (.jump rfl (.call rfl (
          .call rfl (.call rfl (.jump rfl
          (.trim [1, 2, 3, 4, 5, 32, 36, 123, 124, 125, 137, 143, 154,
          168, 236] ?_))))))))))
      all_goals exact rest
    | child x n =>
      cases b <;> refine .call rfl (.no rfl no (
        .call rfl (.jump rfl (.jump rfl (.jump rfl (.call rfl (
          .call rfl (.call rfl (.jump rfl
          (.trim [1, 2, 3, 4, 5, 32, 36, 387, 388, 389, 394, 408,
          423] ?_))))))))))
      all_goals exact rest
    | group a n =>
      cases b <;> refine .call rfl (.no rfl no (
        .call rfl (.jump rfl (.jump rfl (.jump rfl (.call rfl (
          .call rfl (.call rfl (.jump rfl
          (.trim [1, 2, 3, 4, 5, 32, 36, 577, 578, 579, 584, 598,
          613] ?_))))))))))
      all_goals exact rest

private theorem two (x y : Page) (k : Bytes) {test : Prop} (yes : test)
    (rest : visit b m (fun x => x = success out) (fun _ _ => False)
      (after m) es) :
    decideAt b m out (deliver b m test (.two x k y) ++ es) := by
  cases m with
  | mk p data job =>
    cases job with
    | leaf bs tag arg removed =>
      cases b <;> refine .call rfl (.yes rfl yes (
        .call rfl (.jump rfl (.jump rfl (.jump rfl (.call rfl (
          .call rfl (.call rfl (.call rfl (.call rfl (.call rfl (
          .call rfl (.jump rfl
          (.trim [1, 2, 3, 4, 5, 32, 36, 123, 124, 125, 137, 143, 154,
          168, 236] ?_))))))))))))))
      all_goals exact rest
    | child x n =>
      cases b <;> refine .call rfl (.yes rfl yes (
        .call rfl (.jump rfl (.jump rfl (.jump rfl (.call rfl (
          .call rfl (.call rfl (.call rfl (.call rfl (.call rfl (
          .call rfl (.jump rfl
          (.trim [1, 2, 3, 4, 5, 32, 36, 387, 388, 389, 394, 408,
          423] ?_))))))))))))))
      all_goals exact rest
    | group a n =>
      cases b <;> refine .call rfl (.yes rfl yes (
        .call rfl (.jump rfl (.jump rfl (.jump rfl (.call rfl (
          .call rfl (.call rfl (.call rfl (.call rfl (.call rfl (
          .call rfl (.jump rfl
          (.trim [1, 2, 3, 4, 5, 32, 36, 577, 578, 579, 584, 598,
          613] ?_))))))))))))))
      all_goals exact rest

theorem send (ok : m.p.Adjacent) (delivery : Delivers b m es)
    (need : Prop) (x : Joined) (choice : Choose need x) (out : Data) :
    loop b m (fun _ => False) (combine b m out (es ++ deliver b m need x))
      0 (first m.p) := by
  apply sweep ok
  intro out calls rest
  rw [List.append_assoc]
  apply delivery
  cases x with
  | one p => exact one p choice rest
  | two p k q => exact two p q k choice rest

end Direct.Repair
