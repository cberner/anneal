-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LiftBuildSpec
import RedirectEqual
import FlowFields
import TreeEffect
import Init.Data.List.Lemmas

namespace TreeFlow.Lift
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

variable {l : Layer} {r out : Result} {es : List Event}

private def saved (l : Layer) :=
  Dispatch.pack [(1, helper l.c), (2, l.a.old), (3, .word l.sum.toNat),
    (4, .bytes l.key), (5, .bytes l.value), (6, boolean l.right),
    (584, l.a.rd), (588, .word l.i), (589, num l.child),
    (593, .word (l.a.sum l.i).toNat), (600, helper l.c),
    (602, success (immutable l.child l.data))]

private theorem recurse (pos : 0 < l.a.ps.length) (rest : l.back r out 444 es) :
    Run body_102 (success out.arg) 299 (saved l)
      ((if l.right then [l.a.count] else []) ++
        Event.call Site.descendInsert (l.childSource.call l.rightmost) (success r.arg) :: es) := by
  let prefixArgs := (l.childSource.call false).take 5
  have last : l.i = l.a.ps.length - 1 ↔ l.last = true :=
    ⟨fun h => decide_eq_true h, of_decide_eq_true⟩
  have nonempty := Nat.not_lt_of_ge pos
  cases l with
  | mk a sum key value right i child data =>
    cases right with
    | false =>
      exact .jump rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl
        (.trim [1, 2, 3, 584, 588, 589, 593, 597] (rest)))))))
    | true =>
      refine .jump rfl (.call rfl (.check rfl nonempty (.jump rfl
        (.compared prefixArgs _ rfl last ?_))))
      exact .jump rfl (.jump rfl (.jump rfl
        (.trim [1, 2, 3, 584, 588, 589, 593, 597] rest)))

theorem descend (kind : l.a.page.head? = some 2) (pos : 0 < l.a.ps.length)
    (rest : l.back r out 444 es) : l.called r es out := by
  have sub := recurse pos rest
  unfold Layer.called Layer.descend
  rw [List.append_assoc, List.append_assoc]
  cases l with
  | mk a sum key value right i child data =>
    cases a with
    | mk c p page ps ks =>
      cases page with
      | nil => contradiction
      | cons tag page =>
        cases kind
        have nonempty := Nat.succ_pos page.length
        exact .call rfl (.check rfl nonempty (.jump rfl (.call rfl (.call rfl
          (.call rfl (.call rfl (.jump rfl (.call rfl (.jump rfl
          (.jump rfl
          (.trim [1, 2, 3, 4, 5, 6, 584, 588, 589, 593, 600, 602] (sub))))))))))))

end TreeFlow.Lift

namespace TreeFlow.Lift
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

variable {l : Layer} {r out : Result} {es : List Event}

theorem unchanged (kind : l.a.page.head? = some 2) (pos : 0 < l.a.ps.length)
    (none : r.sibling = Option.none) (same : l.Same r) : l.kept r := by
  apply descend kind pos
  cases r with
  | mk x sib g prev =>
    cases none
    exact .jump rfl (.jump rfl (.call rfl (.yes rfl same.1 (.yes rfl same.2
      (.call rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl
      (.done rfl rfl))))))))))

theorem changed (none : r.sibling = Option.none) (different : ¬l.Same r)
    (rest : l.back r out 321 es) :
    l.back r out 444 (l.compare r :: es) := by
  rcases comparePages r.left.1 l.child with eq | ne
  · have dirty : r.left.2.toNat ≠ (l.a.sum l.i).toNat :=
      fun same => different ⟨eq, same⟩
    cases r with
    | mk x sib g prev =>
      cases none
      exact .jump rfl (.jump rfl (.call rfl (.yes rfl eq (.no rfl dirty (.jump rfl
        (.trim [1, 2, 3, 584, 588, 589, 593, 597] (rest)))))))
  cases r with
  | mk x sib g prev =>
    cases none
    exact .jump rfl (.jump rfl (.call rfl (.no rfl ne (.jump rfl
      (.trim [1, 2, 3, 584, 588, 589, 593, 597] (rest))))))

theorem exclusive (kind : l.a.page.head? = some 2) (pos : 0 < l.a.ps.length)
    (none : r.sibling = Option.none) (different : ¬l.Same r) :
    l.inplace r := by
  refine descend kind pos (changed none different ?_)
  cases r with
  | mk x sib g prev =>
    cases none
    refine .jump rfl (.jump rfl (.call rfl (.call rfl (.jump rfl (.call rfl
      (.jump rfl (.call rfl (.jump rfl (.jump rfl (.call rfl
      (.trim [588, 597, 656, 668] ?_)))))))))))
    change Run _ _ 334 (Dispatch.pack [(588, .word l.i),
      (597, (Result.mk x Option.none g prev).arg),
      (656, writable l.p), (668, .page l.a.page)]) _
    exact .call rfl (.call rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl
      (.jump rfl (.jump rfl (.done rfl rfl))))))))

end TreeFlow.Lift

namespace TreeFlow.Lift
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

variable {l : Layer} {r : Result}

theorem copied (kind : l.a.page.head? = some 2) (pos : 0 < l.a.ps.length)
    (none : r.sibling = Option.none) (different : ¬l.Same r)
    (q : Page) (buf : Bytes) (size : buf.length = l.a.page.length) :
    l.copied r q buf := by
  refine descend kind pos (changed none different ?_)
  cases r with
  | mk x sib g prev =>
    cases none
    have copy : 0 ≤ buf.length ∧ buf.length ≤ buf.length ∧
        l.a.page.length = buf.length - 0 :=
      ⟨Nat.zero_le _, Nat.le_refl _, size.symm⟩
    refine .jump rfl (.jump rfl (.call rfl (.call rfl (.jump rfl (.jump rfl
      (.jump rfl (.jump rfl (.call rfl (.call rfl (.jump rfl (.call rfl
      (.jump rfl (.jump rfl (.call rfl
      (.trim [1, 2, 588, 597, 685, 687, 703] ?_)))))))))))))))
    change Run _ _ 351 (Dispatch.pack [(1, helper l.c), (2, l.a.old),
      (588, .word l.i), (597, (Result.mk x Option.none g prev).arg),
      (685, num l.p), (687, writable q), (703, .page buf)]) _
    exact .call rfl (.copy rfl copy (.call rfl (.call rfl (.call rfl (.call rfl
      (.jump rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl
      (.jump rfl (.done rfl rfl)))))))))))))

end TreeFlow.Lift

namespace TreeFlow.Lift
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

variable {l : Layer} {d : Directory} {s : Store}

theorem visited (pages : PageLog.Law) (valid : Base l d s) : Visited l := by
  let ⟨support, free, base, found, saved, atI⟩ := valid
  have branch : Valid l.c s l.p (.branch l.a.ps l.a.ks) := base _ _ found
  let ⟨_, _, _, limit, size, _⟩ := branch
  refine ⟨access pages support free base found saved,
    (List.getElem?_eq_some_iff.mp atI).1, size, ?_⟩
  rw [size]
  exact Nat.lt_of_le_of_lt (Nat.succ_le_succ limit) (by decide)

theorem validCall (v : Visited l) :
    l.a.page.head? = some 2 ∧ 0 < l.a.ps.length := by
  let ⟨⟨_, _, _, opened, _⟩, pos, _⟩ := v
  exact ⟨opened.fields.header.kind, Nat.lt_of_le_of_lt (Nat.zero_le _) pos⟩

theorem noSibling (pages : PageLog.Law) : NoSibling := by
  intro l d s r valid none child
  have seen := visited pages valid
  let ⟨kind, pos⟩ := validCall seen
  let ⟨support, free, base, found, saved, _⟩ := valid
  refine ⟨seen, equality _ _, fun same =>
    ⟨unchanged kind pos none same, verified pages support free base trivial⟩, ?_⟩
  intro diff
  refine ⟨exclusive kind pos none diff, verified pages support free base
    ⟨⟨found, seen.2.1, child⟩, trivial⟩, ?_⟩
  intro q buf grant
  let ⟨⟨fresh, size⟩, len⟩ := grant
  have branch : Valid l.c s l.p (.branch l.a.ps l.a.ks) := base _ _ found
  let ⟨_, _, old⟩ := branch
  let ⟨_, got, cap, _⟩ := branchBuffer support old
  rw [saved] at got
  cases got
  have eq := size.extent.symm.trans (len.trans cap)
  have ne := different fresh found
  exact ⟨copied kind pos none diff q buf len, verified pages support free base
    ⟨⟨fresh, size.valid, eq, found⟩, ⟨here _ _ _, seen.2.1, child⟩,
      ⟨_, (away _ _ ne).trans ((away _ _ ne).trans found)⟩, trivial⟩⟩

end TreeFlow.Lift

namespace TreeFlow.Lift
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

def state (b : Add) :=
  [(1, helper b.l.c), (2, b.a.old), (584, b.a.rd), (588, .word b.l.i),
    (597, b.sibling.arg), (729, branchBuilder)]

def loop (b : Add) (out : Result) (i : Nat) :=
  Run body_102 (success out.arg) 380
    (Dispatch.pack (state b ++ [(768, .range (i + 1) b.a.ps.length)]))

def finish (b : Add) (out : Result) :=
  Run body_102 (success out.arg) 383 (Dispatch.pack (state b))

variable {b : Add} {out : Result} {es : List Event}

theorem step (i : Nat) (p : Page) (k : Bytes)
    (more : i + 1 < b.a.ps.length)
    (rest : loop b out (i + 1) es) :
    loop b out i (events b.a (.copy i k :: b.emit (i + 1) p []) ++ es) := by
  have pos := Nat.not_lt_of_ge (Nat.succ_pos i)
  unfold Add.emit
  by_cases yes : i + 1 = b.l.i
  · rw [ite_eq_left yes]
    exact .more rfl more (.jump rfl (.check rfl pos (.call rfl (.jump rfl
      (.call rfl (.yes rfl yes (.call rfl (.jump rfl (.call rfl
      (.call rfl (.jump rfl (.jump rfl
      (.trim [1, 2, 584, 588, 597, 729, 768] (rest))))))))))))))
  rw [ite_eq_right yes]
  exact .more rfl more (.jump rfl (.check rfl pos (.call rfl (.jump rfl
    (.call rfl (.no rfl yes (.call rfl (.jump rfl (.call rfl (.jump rfl
    (.call rfl (.jump rfl (.jump rfl
    (.trim [1, 2, 584, 588, 597, 729, 768] (rest)))))))))))))))

theorem next (i : Nat) (ps : List Page) (ks : List Bytes)
    (len : i + 1 + ps.length = b.a.ps.length)
    (size : ps.length = ks.length) (rest : finish b out es) :
    loop b out i (events b.a (b.tail i ps ks) ++ es) := by
  induction ps generalizing i ks with
  | nil =>
    have stop := Nat.le_of_eq len.symm
    cases ks
    · exact .stop rfl stop (.jump rfl (.trim [1, 2, 584, 588, 597, 729] rest))
    · contradiction
  | cons p ps ih =>
    cases ks with
    | nil => contradiction
    | cons k ks =>
      have move : i + 1 + 1 + ps.length = b.a.ps.length := by
        rw [Nat.add_right_comm]
        exact len
      have more := Nat.lt_of_succ_le (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_of_eq move))
      have done := step i p k more (ih _ ks move (Nat.succ.inj size))
      rw [Add.tail]
      unfold Add.emit at done ⊢
      by_cases eq : i + 1 = b.l.i
      · rw [ite_eq_left eq] at done ⊢
        exact done
      rw [ite_eq_right eq] at done ⊢
      exact done

end TreeFlow.Lift

namespace TreeFlow.Lift
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

variable {b : Add} {out : Result} {es : List Event}

private theorem first (p : Page) (rest : loop b out 0 es) :
    Run body_102 (success out.arg) 364 (Dispatch.pack (state b))
      (events b.a (b.emit 0 p []) ++ b.a.count :: es) := by
  unfold Add.emit
  by_cases left : 0 = b.l.i
  · rw [ite_eq_left left]
    exact .yes rfl left.symm (.call rfl (.jump rfl (.call rfl (.call rfl (.jump rfl
      (.call rfl (.jump rfl (.jump rfl
      (.trim [1, 2, 584, 588, 597, 729, 768] (rest))))))))))
  rw [ite_eq_right left]
  exact .no rfl (Ne.symm left) (.call rfl (.jump rfl (.call rfl (.jump rfl (.call rfl
    (.jump rfl (.call rfl (.jump rfl (.jump rfl
    (.trim [1, 2, 584, 588, 597, 729, 768] (rest)))))))))))

theorem gather (seen : Visited b.l) (p : Page) (ps : List Page)
    (original : b.a.ps = p :: ps) (rest : finish b out (b.finish es)) :
    b.l.called b.sibling (b.gather p ps es) out := by
  let ⟨kind, pos⟩ := validCall seen
  have links : b.a.ps.length = b.a.ks.length + 1 := seen.2.2.1
  rw [original] at links
  have len : 0 + 1 + ps.length = b.a.ps.length := by
    rw [original, Nat.add_comm]
    rfl
  have full := first p (next 0 ps b.a.ks len (Nat.succ.inj links) rest)
  have add := Nat.not_le_of_lt seen.2.2.2
  apply descend kind pos
  exact .jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl
    (.jump rfl (.jump rfl (.call rfl (.check rfl add (.call rfl
    (.call rfl (.trim [1, 2, 584, 588, 597, 729] (full)))))))))))))

end TreeFlow.Lift

namespace TreeFlow.Lift
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

variable {b : Add} {out : Result} {es : List Event}

private theorem dispose (b : Add) (out : Result) :
    Run body_102 (success out.arg) 421
      (Dispatch.pack [(1, helper b.l.c), (2, b.a.old), (597, b.sibling.arg),
        (816, out.arg)]) [b.a.readNumber, released b.l.c b.l.p] := by
  exact .call rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl
    (.done rfl rfl))))))

private theorem finishCall (seen : Visited b.l)
    (rest : finish b out (b.finish es)) : built b es out := by
  have pos : 0 < b.a.ps.length := (validCall seen).2
  cases h : b.a.ps with
  | nil => rw [h] at pos; contradiction
  | cons p ps => exact ⟨p, ps, h, gather seen p ps h rest⟩

theorem growCall (seen : Visited b.l) (small : ¬b.split) (p : Page) :
    grow b p := by
  refine finishCall seen ?_
  exact .call rfl (.no rfl small (.call rfl (.jump rfl (.jump rfl (.call rfl
    (.jump rfl
    (.trim [1, 2, 597, 816] (dispose b (forward b.r (p, stale) none)))))))))

theorem promoteCall (seen : Visited b.l) (big : b.split) (p q : Page)
    (k : Bytes) : promote b p q k := by
  refine finishCall seen ?_
  exact .call rfl (.yes rfl big (.call rfl (.jump rfl (.jump rfl (.jump rfl
    (.call rfl (.jump rfl (.call rfl (.call rfl (.jump rfl (.jump rfl
    (.trim [1, 2, 597, 816] (dispose b (forward b.r (p, stale) (some (k, q, stale))))))))))))))))

end TreeFlow.Lift
