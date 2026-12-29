-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryGateSpec
import RedirectEqual

namespace Direct.Path
open Spec Dispatch TreeFlow TreeFlow.Grow PlanDelete

theorem leaf (b : Bool) (a : Source) (i : Nat) (hit right : Bool)
    (kind : a.page.head? = some 1) :
    Leaf b a i hit right := by
  cases a with
  | mk c p page sum n key value =>
    cases page with
    | nil => contradiction
    | cons tag bs =>
      cases kind
      have pos := Nat.succ_pos bs.length
      cases hit with
      | true =>
        refine ⟨49, .inr ⟨.inl rfl, rfl⟩, ?_⟩
        cases b <;> exact .call rfl (.check rfl pos (.jump rfl (.call rfl (
          .call rfl (.call rfl (.call rfl (.call rfl (.jump rfl
          (.cut ⟨rfl, _, _, rfl, rfl, rfl⟩)))))))))
      | false =>
        by_cases large : LeafEdit.count (1 :: bs) = 1 ∧
            c.pageSize ≤ LeafEdit.total c (1 :: bs)
        · refine ⟨14, .inl ⟨rfl, large, rfl⟩, ?_⟩
          cases b <;> exact .call rfl (.check rfl pos (.jump rfl (.call rfl (
            .call rfl (.call rfl (.call rfl (.call rfl (.jump rfl (
            .call rfl (.call rfl (.yes rfl large
            (.cut ⟨rfl, _, _, rfl, rfl, rfl⟩))))))))))))
        refine ⟨49, .inr ⟨.inr large, rfl⟩, ?_⟩
        cases b <;> exact .call rfl (.check rfl pos (.jump rfl (.call rfl (
          .call rfl (.call rfl (.call rfl (.call rfl (.jump rfl (
          .call rfl (.call rfl (.no rfl large (.jump rfl
          (.cut ⟨rfl, _, _, rfl, rfl, rfl⟩)))))))))))))

theorem returned (b : Bool) (l : Lift.Layer) (r : Result) :
    ∃ pc, gate l r pc ∧
      back b l r pc 457 (pack (saved l r)) (compare b l r) := by
  cases r with
  | mk left sib inserted old =>
    cases sib with
    | some pair =>
      refine ⟨362, rfl, ?_⟩
      cases b <;> exact .jump rfl (.jump rfl (.jump rfl (.jump rfl (
        .jump rfl (.jump rfl (.jump rfl (.jump rfl
        (.cut ⟨rfl, _, _, rfl, rfl, rfl⟩))))))))
    | none =>
      rcases comparePages left.1 l.child with eq | ne
      · by_cases same : left.2.toNat = (l.a.sum l.i).toNat
        · refine ⟨317, .inl ⟨⟨eq, same⟩, rfl⟩, ?_⟩
          cases b <;> exact .jump rfl (.jump rfl (.call rfl (.yes rfl eq
            (.yes rfl same (.cut ⟨rfl, _, _, rfl, rfl, rfl⟩)))))
        refine ⟨324, .inr ⟨fun h => same h.2, rfl⟩, ?_⟩
        cases b <;> exact .jump rfl (.jump rfl (.call rfl (.yes rfl eq
          (.no rfl same (.jump rfl (.jump rfl (.jump rfl
          (.cut ⟨rfl, _, _, rfl, rfl, rfl⟩))))))))
      refine ⟨324, .inr ⟨fun h => ne h.1, rfl⟩, ?_⟩
      cases b <;> exact .jump rfl (.jump rfl (.call rfl (.no rfl ne (.jump rfl
        (.jump rfl (.jump rfl (.cut ⟨rfl, _, _, rfl, rfl, rfl⟩)))))))

private def prepared (l : Lift.Layer) :=
  pack [(1, helper l.c), (2, l.a.old), (3, .word l.sum.toNat),
    (4, .bytes l.key), (5, .bytes l.value), (6, boolean l.right),
    (590, l.a.rd), (594, .word l.i), (595, num l.child),
    (599, .word (l.a.sum l.i).toNat), (606, helper l.c),
    (608, success (immutable l.child l.data)), (912, boolean true)]

private theorem recurse {l : Lift.Layer} {r : Result} {pc : Nat} (b : Bool)
    (pos : 0 < l.a.ps.length)
    (rest : back b l r pc 457 (pack (saved l r)) (compare b l r)) :
    back b l r pc 300 (prepared l)
      ((if l.right then [Event.call 28 [l.a.rd] (.word l.a.ps.length)]
        else []) ++
        Event.call 183 (l.childSource.call l.rightmost) (success r.arg) ::
          compare b l r) := by
  let prefixArgs := (l.childSource.call false).take 5
  have last : l.i = l.a.ps.length - 1 ↔ l.last = true :=
    ⟨fun h => decide_eq_true h, of_decide_eq_true⟩
  have nonempty := Nat.not_lt_of_ge pos
  cases l with
  | mk a sum key value right i child data =>
    cases right with
    | false =>
      cases b <;> exact .jump rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl (
        .jump rfl (.jump rfl
        (.trim [1, 2, 3, 590, 594, 595, 599, 603, 912] rest)))))))
    | true =>
      cases b <;> exact .jump rfl (.call rfl (.check rfl nonempty (.jump rfl
        (.compared prefixArgs _ rfl last
          (.jump rfl (.jump rfl (.jump rfl (.jump rfl
            (.trim [1, 2, 3, 590, 594, 595, 599, 603, 912] rest)))))))))

theorem follow (b : Bool) (l : Lift.Layer) (r : Result)
    (seen : Lift.Visited l) : BranchPath b l r := by
  obtain ⟨_, _, _, read, _⟩ := seen.1
  have kind := read.fields.header.kind
  obtain ⟨pc, g, step⟩ := returned b l r
  refine ⟨pc, g, ?_⟩
  have lower := recurse b (Nat.lt_of_le_of_lt (Nat.zero_le _) seen.2.1) step
  unfold route
  rw [List.append_assoc, List.append_assoc]
  cases l with
  | mk a sum key value right i child data =>
    cases a with
    | mk c p page ps ks =>
      cases page with
      | nil => contradiction
      | cons tag bs =>
        cases kind
        have pos := Nat.succ_pos bs.length
        cases b <;> exact .call rfl (.check rfl pos (.jump rfl (.call rfl (
          .call rfl (.call rfl (.call rfl (.jump rfl (.call rfl (
          .jump rfl (.jump rfl
          (.trim [1, 2, 3, 4, 5, 6, 590, 594, 595, 599, 606,
          608, 912] lower)))))))))))

open TreeFlow.Cascade

theorem routed (b : Bool) {d s a right r rs ids}
    (run : Traversed d s a right r rs ids) :
    Routed b d s a right r rs ids := by
  induction run with
  | tip t opened proved =>
    exact .tip t opened (leaf b _ _ _ _ proved.2.2.2.1.2.1.header.kind) proved
  | step l op _ same ran upper ih =>
    exact .step l op ih (follow b _ _ upper.2.1) same ran upper

end Direct.Path
