-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BatchWriteSpec
import FlowFields
import TreeEffect
import BuilderLimit
import BatchSpec
import Init.Data.List.Lemmas
import BatchFit
import BatchDouble
import BatchSingle

namespace TreeFlow.Rebuild
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget LeafCall

variable {c : Config} {d : Directory} {s : Store} {xs ys : List Entry}
  {g h : Grant}

theorem prepared (pages : PageLog.LeafPlan) (support : Supported c)
    (fit : Fit c xs) (mem : ys ∈ Spec.pack c xs) (grant : g.Fits c d ys) :
    Ready c d g.p (g.make ys).op :=
  pages _ _ _ support.1 fit.pairs fit.ordered fit.keys fit.values
    (.inl (.write xs fit.count)) ys mem _ _ _ grant.1.1 grant.1.2 grant.2

theorem one (pages : PageLog.Law) (support : Supported c)
    (free : Disjoint d) (base : Present c s d)
    (ready : Ready c d g.p (g.make xs).op) :
    onePage c d s xs g := by
  have checked := verified pages support free base (rs := [g.make xs]) ⟨ready, trivial⟩
  refine ⟨checked, ?_⟩
  let ⟨_, _, db, done, present, separate, _⟩ := checked
  change some (PageLog.put s g.p (some (g.image c xs))) = some db at done
  cases done
  exact leafFields pages support separate present (p := g.p) (here _ _ _) (here _ _ _)

theorem both (pages : PageLog.Law) (support : Supported c)
    (free : Disjoint d) (base : Present c s d)
    (left : Ready c d g.p (g.make xs).op)
    (right : Ready c (PageLog.advance d (g.make xs)) h.p (h.make ys).op) :
    Verified c d s [g.make xs, h.make ys] ∧
      Fields.LeafFields c (g.image c xs) xs ∧
      Fields.LeafFields c (h.image c ys) ys := by
  have first := one pages support free base left
  have all := verified pages support free base (rs := [g.make xs, h.make ys])
    ⟨left, right, trivial⟩
  refine ⟨all, first.2, ?_⟩
  let ⟨_, _, db, done, present, separate, _⟩ := all
  change some (PageLog.put (PageLog.put s g.p (some (g.image c xs)))
    h.p (some (h.image c ys))) = some db at done
  cases done
  exact leafFields pages support separate present (p := h.p) (here _ _ _) (here _ _ _)

theorem packed (pages : PageLog.Law) (plans : PageLog.LeafPlan)
    (sizing : LeafSplit) : PackLaw := by
  intro c d s xs support free base fit
  refine ⟨BuilderLimit.requests.1 _ _ fit.pairs fit.count, ?_, ?_⟩
  · intro small g grant
    unfold divide at small
    have mem : xs ∈ Spec.pack c xs := by
      rw [Spec.pack, ite_eq_right small, Spec.single]
      cases xs with
      | nil => exact False.elim (fit.nonempty rfl)
      | cons x xs => exact .head _
    have ready := prepared plans support fit mem grant
    exact ⟨one pages support free base ready, fun _ _ was =>
      verified pages support free base (freshThenRetire ready grant.1.1 was)⟩
  intro big j l r
  let ⟨pos, below, len, _⟩ := sizing c xs big.1 fit.count
  refine ⟨pos, below, len, ?_⟩
  intro g h ga gb
  unfold divide at big
  have groups : Spec.pack c xs = [l, r] := by rw [Spec.pack, ite_eq_left big]; rfl
  have left := prepared plans support fit (by rw [groups]; exact .head _) ga
  have right := prepared plans support fit (by rw [groups]; exact .tail _ (.head _)) gb
  refine ⟨both pages support free base left right, ?_⟩
  intro p node was
  have kept : PageLog.advance d (g.make l) p = some node :=
    (away _ _ (different ga.1.1 was)).trans was
  exact verified pages support free base ⟨left, freshThenRetire right gb.1.1 kept⟩

end TreeFlow.Rebuild

namespace TreeFlow.Rebuild
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget LeafCall

variable {a : Source} {x : Slot} {i : Nat} {r : Result} {es : List Event}

private theorem keep (kv : Entry) (more : i < n a) (ne : i ≠ x.i)
    (rest : inLoop a x r (i + 1) es) :
    inLoop a x r i (atEntry a i kv :: key kv :: val kv :: push kv :: es) := by
  cases x with
  | mk j found right own =>
    cases found with
    | false =>
      exact .more rfl more (.jump rfl (.no rfl ne (.jump rfl (.jump rfl (.call rfl
        (.jump rfl (.call rfl (.call rfl (.call rfl (.jump rfl (.jump rfl
        (.trim [1, 2, 4, 5, 13, 19, 20, 348, 362] (rest)))))))))))))
    | true =>
      exact .more rfl more (.jump rfl (.no rfl ne (.jump rfl (.jump rfl (.yes rfl ne
        (.jump rfl (.call rfl (.jump rfl (.call rfl (.call rfl (.call rfl
        (.jump rfl (.jump rfl
        (.trim [1, 2, 4, 5, 13, 19, 20, 348, 362] (rest)))))))))))))))

theorem front (l : List Entry) (pos : i + l.length = x.i) (bound : x.i ≤ n a)
    (rest : inLoop a x r x.i es) : inLoop a x r i (collect a i l ++ es) := by
  induction l generalizing i with
  | nil => exact (show i = x.i from pos) ▸ rest
  | cons kv l ih =>
    have next : i + 1 + l.length = x.i := by
      rw [Nat.add_right_comm]
      exact pos
    have lt := Nat.lt_of_succ_le (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_of_eq next))
    exact keep kv (Nat.lt_of_lt_of_le lt bound) (Nat.ne_of_lt lt) (ih next)

theorem back (ys : List Entry) (lt : x.i < i) (len : i + ys.length = n a)
    (rest : after a x r es) :
    inLoop a x r i (collect a i ys ++ count a :: es) := by
  induction ys generalizing i with
  | nil =>
    have endPos : i = n a := len
    have ne := Nat.ne_of_gt (Nat.lt_of_lt_of_le lt (Nat.le_of_eq endPos))
    have endLoop := Nat.le_of_eq endPos.symm
    exact .stop rfl endLoop (.jump rfl (.call rfl (.no rfl ne (.jump rfl
      (.trim [1, 2, 4, 5, 13, 19, 20, 348] (rest))))))
  | cons kv ys ih =>
    have next : i + 1 + ys.length = n a := by
      rw [Nat.add_right_comm]
      exact len
    have more := Nat.lt_of_succ_le (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_of_eq next))
    exact keep kv more (Nat.ne_of_gt lt) (ih (Nat.lt_succ_of_lt lt) next)

theorem atLast (endPos : x.i = n a) (rest : after a x r es) :
    inLoop a x r x.i (count a :: push (a.k, a.v) :: es) := by
  have endLoop := Nat.le_of_eq endPos.symm
  exact .stop rfl endLoop (.jump rfl (.call rfl (.yes rfl endPos.symm (.call rfl
    (.jump rfl (.trim [1, 2, 4, 5, 13, 19, 20, 348] (rest)))))))

end TreeFlow.Rebuild

namespace TreeFlow.Rebuild
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget LeafCall

variable {a : Source} {x : Slot} {i : Nat} {r : Result} {es : List Event}

theorem middle (ys : List Entry) (more : x.i < n a)
    (len : advance x + ys.length = n a) (rest : after a x r es) :
    inLoop a x r x.i (push (a.k, a.v) ::
      (collect a (advance x) ys ++ count a :: es)) := by
  cases x with
  | mk i found right own =>
    cases found with
    | true =>
      have same : i = i := rfl
      exact .more rfl more (.jump rfl (.yes rfl same (.call rfl (.jump rfl (.jump rfl
        (.no rfl (fun h => h rfl) (.jump rfl (.jump rfl
        (.trim [1, 2, 4, 5, 13, 19, 20, 348, 362] (back ys (Nat.lt_succ_self i) len rest))))))))))
    | false =>
      cases ys with
      | nil => exact False.elim (Nat.ne_of_lt more len)
      | cons kv ys =>
        have next : i + 1 + ys.length = n a := by
          rw [Nat.add_right_comm]
          exact len
        exact .more rfl more (.jump rfl (.yes rfl rfl (.call rfl (.jump rfl (.jump rfl
          (.call rfl (.jump rfl (.call rfl (.call rfl (.call rfl
          (.jump rfl (.jump rfl
          (.trim [1, 2, 4, 5, 13, 19, 20, 348, 362] (back ys (Nat.lt_succ_self i) next rest))))))))))))))

theorem fill (l ys : List Entry) (pos : l.length = x.i)
    (len : advance x + ys.length = n a) (rest : after a x r es) :
    inLoop a x r 0 (feed a x l ys ++ es) := by
  have le : x.i ≤ advance x := by
    unfold advance
    cases x.found
    · exact Nat.le_refl _
    · exact Nat.le_succ _
  have bound := Nat.le_trans le (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_of_eq len))
  unfold feed
  rw [List.append_assoc]
  refine front l ((Nat.zero_add _).trans pos) bound ?_
  by_cases last : x.i = n a
  · rw [ite_eq_left last]
    exact atLast last rest
  rw [ite_eq_right last, List.cons_append, List.append_assoc]
  exact middle _ (Nat.lt_of_le_of_ne bound last) len rest

theorem start (kv : Entry) (l ys : List Entry) (ok : LeafCall.Checked a)
    (build : x.Build a kv) (pos : l.length = x.i)
    (len : advance x + ys.length = n a) (rest : after a x r es) :
    Call a x.right (opening a x kv l ys ++ es) r := by
  have add := Nat.not_le_of_lt ok.1
  unfold opening
  rw [List.append_assoc, List.append_assoc]
  apply build
  exact .call rfl (.check rfl add (.call rfl (.call rfl (.call rfl (.call rfl
    (.jump rfl (.jump rfl
    (.trim [1, 2, 4, 5, 13, 19, 20, 348, 362] (fill l ys pos len rest)))))))))

end TreeFlow.Rebuild

namespace TreeFlow.Rebuild
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget LeafCall

private theorem located {a : Source} {page : Bytes} {xs : List Entry} {i : Nat}
    (fields : Fields.LeafFields a.c page xs) (got : xs[i]? = some (a.k, a.v)) :
    guardedAt a page i := by
  refine ⟨?_, (entry fields got).1⟩
  rw [LeafEdit.count, fields.header.count.read]
  exact (List.getElem?_eq_some_iff.mp got).1

theorem law (pages : PageLog.Law) (packs : PackLaw) : Law := by
  intro a d s x kv l r base pairs gap pos build
  let xs := update a l r
  have facts := fit base pairs gap
  have groups := packs a.c d s xs base.support base.free base.present facts
  have budget := safe pages base
  have len := countRows budget pos
  have added : xs[x.i]? = some (a.k, a.v) := by rw [← pos]; exact atIndex
  refine ⟨facts, groups, ?_, ?_⟩
  · intro small g ga bs
    let ⟨access, retire⟩ := groups.2.1 small g ga
    exact ⟨located access.2 added,
      start _ _ _ budget.1 build pos len (whole a x xs g.p bs small),
      retire _ _ base.node⟩
  intro big j left right g h ga hb u v
  let ⟨_, _, count, grants⟩ := groups.2.2 big
  let ⟨⟨_, first, second⟩, retire⟩ := grants _ _ ga hb
  have splitAt : LeafEdit.count u = j := first.header.count.read.trans count
  refine ⟨splitAt, ?_, fun sep =>
    start _ _ _ budget.1 build pos len (two a x xs g.p h.p sep u v big),
    retire _ _ base.node⟩
  unfold onSide
  rw [splitAt]
  dsimp only
  by_cases before : x.i < j
  · rw [ite_eq_left before]
    exact located first ((List.getElem?_take_of_lt before).trans added)
  rw [ite_eq_right before]
  apply located second
  rw [List.getElem?_drop, Nat.add_sub_of_le (Nat.le_of_not_lt before)]
  exact added

end TreeFlow.Rebuild
