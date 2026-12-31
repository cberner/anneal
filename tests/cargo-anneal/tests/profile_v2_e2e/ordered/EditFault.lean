-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditFaultSpec
import WriteCalls
import TableApiEdit

namespace TableProgress.Fault
open Spec Dispatch TreeFlow TreeFlow.Grow PlanDelete

theorem refusedRoot (b c p n sum k v e) : Refused b c p n sum k v e := by
  refine ⟨?_, ?_⟩
  · cases b <;> exact .jump rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (
      .jump rfl (.jump rfl (.jump rfl (.jump rfl (.cut ⟨_, rfl, rfl⟩))))))))))
  · cases b <;> exact .jump rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (
      .jump rfl (.jump rfl (.jump rfl (.cut ⟨_, rfl, rfl⟩)))))))))

theorem denied (b a e) : Denied b a e := by
  refine ⟨?_, ?_⟩
  · cases b <;> exact .jump rfl (.call rfl (.jump rfl (.jump rfl (.call rfl (.jump rfl (
      .jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (
      .cut ⟨_, rfl, rfl⟩)))))))))))))
  · cases b <;> exact .jump rfl (.call rfl (.jump rfl (.jump rfl (.call rfl (.jump rfl (
      .jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (
      .cut ⟨_, rfl, rfl⟩))))))))))))

theorem noLeaf (b : Bool) (c : Config) (k v e) (same : c.keyWidth = c.valueWidth) :
    NoLeaf b c k v e := by
  cases c with
  | mk size kw vw lt =>
    change kw = vw at same
    subst vw
    cases b <;> exact .jump rfl (.jump rfl (.call rfl (.call rfl (.call rfl (.call rfl (
        .call rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (
        .cut ⟨_, rfl, rfl⟩)))))))))))))

theorem failedInsert {f k v} (tk : Point.typed f k) (tv : Point.typed f v)
    (fits : Fits k v) (c i xs e) : FailedInsert f c (.tagged i xs) k v e := by
  refine ⟨Update.setup f c _, Update.encoded tk, Update.encoded tv, ?_, ?_, ?_⟩
  · cases f <;> exact .call rfl (.jump rfl (.call rfl (.jump rfl (.call rfl (.jump rfl (
      .jump rfl (.done rfl rfl)))))))
  · cases f <;> exact .call rfl (.call rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl (
      .jump rfl (.jump rfl (.call rfl (.jump rfl (.done rfl rfl))))))))))
  · intro name
    unfold Fits at fits
    rw [fits]
    exact ((TableApi.insert tk tv c _ Point.absent).1.2 name e).2.1

theorem failedRemove {f k} (tk : Point.typed f k) (c i xs e) :
    FailedRemove f c (.tagged i xs) k e := by
  refine ⟨Update.setup f c _, Update.encoded tk, ?_, ?_, ?_⟩
  · cases f <;> exact .call rfl (.jump rfl (.call rfl (.jump rfl (.done rfl rfl))))
  · cases f <;> exact .call rfl (.call rfl (.jump rfl (.call rfl (.call rfl (
      .done rfl rfl)))))
  · intro name
    exact ((TableApi.insert tk tk c _ Point.absent).1.2 name e).2.2

private theorem erase (b : Bool) (l : Lift.Layer) (below e)
    (kind : l.a.page.head? = some 2) : removing b l below e := by
  constructor
  · cases l with
    | mk a sum key value right i child data =>
      cases a with
      | mk c p page ps ks =>
        cases page with
        | nil => contradiction
        | cons tag bs =>
          cases kind
          have pos := Nat.succ_pos bs.length
          cases b <;> exact .call rfl (.check rfl pos (.jump rfl (.call rfl (.jump rfl (
              .done rfl rfl)))))
  · cases below with
    | false => cases b <;> exact .call rfl (.call rfl (.call rfl (.call rfl (.call rfl (
        .jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (
        .call rfl (.done rfl rfl)))))))))))))
    | true => cases b <;> exact .call rfl (.call rfl (.call rfl (.call rfl (.call rfl (
        .jump rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (
        .jump rfl (.jump rfl (.jump rfl (.call rfl (.done rfl rfl))))))))))))))))

private theorem releasePage (b : Bool) (l : Lift.Layer) (e : Data) :
    Run (Direct.Path.insert b) (Point.err e) 481 (pack [(0, Point.err e), (2, l.a.old)])
      [Direct.Path.release l.p l.a.page] := by
  cases b <;> exact .call rfl (.done rfl rfl)

-- The residual branch reads the old page, the pending Result and
-- the live drop flag. Neither path enters the parent rewrite.
private theorem refusedChild (b : Bool) (l : Lift.Layer) (e) :
    Run (Direct.Path.insert b) (Point.err e) 298
      (pack [(2, l.a.old), (609, Point.err e), (912, boolean true)])
      [Direct.Path.release l.p l.a.page] := by
  cases b <;> exact .jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (
      .jump rfl (.jump rfl (.trim [0, 2] (releasePage _ l e)))))))))

private theorem refusedLower (b : Bool) (l : Lift.Layer) (e) :
    Run (Direct.Path.insert b) (Point.err e) 308
      (pack [(2, l.a.old), (605, Point.err e), (608, success (immutable l.child l.data)),
        (912, boolean true)]) [Direct.Path.release l.p l.a.page] := by
  cases b <;> exact .jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (
      .jump rfl (.jump rfl (.trim [0, 2] (releasePage _ l e)))))))))

private def prepared (l : Lift.Layer) :=
  pack [(1, helper l.c), (2, l.a.old), (3, .word l.sum.toNat),
    (4, .bytes l.key), (5, .bytes l.value), (6, boolean l.right),
    (590, l.a.rd), (594, .word l.i), (595, num l.child),
    (599, .word (l.a.sum l.i).toNat), (606, helper l.c),
    (608, success (immutable l.child l.data)), (912, boolean true)]

private theorem recurse (b : Bool) (l : Lift.Layer) (e) (pos : 0 < l.a.ps.length) :
    Run (Direct.Path.insert b) (Point.err e) 300 (prepared l)
      (((if l.right then [Event.call 28 [l.a.rd] (.word l.a.ps.length)] else []) ++
        [.call 183 (l.childSource.call l.rightmost) (Point.err e)]) ++
          [Direct.Path.release l.p l.a.page]) := by
  have tail := refusedLower b l e
  let prefixArgs := (l.childSource.call false).take 5
  have last : l.i = l.a.ps.length - 1 ↔ l.last = true :=
    ⟨fun h => decide_eq_true h, of_decide_eq_true⟩
  have nonempty := Nat.not_lt_of_ge pos
  cases l with
  | mk a sum key value right i child data =>
    cases right with
    | false =>
      cases b <;> exact .jump rfl (.jump rfl (.call rfl (.trim [2, 605, 608, 912] tail)))
    | true =>
      cases b <;> exact .jump rfl (.call rfl (.check rfl nonempty (.jump rfl
        (.compared prefixArgs _ rfl last (.trim [2, 605, 608, 912] tail)))))

theorem frame (b : Bool) (l : Lift.Layer) (below e)
    (kind : l.a.page.head? = some 2) (bound : l.i < l.a.ps.length) : Frame b l below e := by
  refine ⟨?_, erase b l below e kind⟩
  have stop := refusedChild b l e
  have go := recurse b l e (Nat.lt_of_le_of_lt (Nat.zero_le _) bound)
  cases l with
  | mk a sum key value right i child data =>
    cases a with
    | mk c p page ps ks =>
      cases page with
      | nil => contradiction
      | cons tag bs =>
        cases kind
        have pos := Nat.succ_pos bs.length
        cases below with
        | false =>
          cases b <;> exact .call rfl (.check rfl pos (.jump rfl (.call rfl (.call rfl (
              .call rfl (.call rfl (.jump rfl (.call rfl (.trim [2, 609, 912] stop)))))))))
        | true =>
          cases b <;> exact .call rfl (.check rfl pos (.jump rfl (.call rfl (.call rfl (
              .call rfl (.call rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl (
              .trim [1, 2, 3, 4, 5, 6, 590, 594, 595, 599, 606, 608, 912] go)))))))))))

end TableProgress.Fault
