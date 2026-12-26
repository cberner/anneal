-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import NearLawSpec
import Init.Data.List.Lemmas
import InnerMerge
import JoinedFit
import RootWrites

namespace TreeFlow.Repair
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

variable {a : Leaves} {out : Data} {es : List Event}

theorem startNear (ok : a.p.Adjacent) (many : 1 < a.cut.n)
    (len : a.ids.length ≤ a.cut.n) (rest : a.enter out es) :
    a.past out es := by
  have bound := ok.peer
  have next (j : Nat) (eq : j = a.p.neighbor) :
      Run body_0 (success out) 75 (Dispatch.pack (a.p.initial ++
        [(122, a.sel), (123, a.cut.rd), (135, .word a.cut.kept), (141, .word j)]))
        (a.lookup ++ es) := by
    cases eq
    refine .call rfl (.yes rfl bound (.call rfl (.jump rfl (.call rfl (.jump rfl
      (.jump rfl (.call rfl (.call rfl (.call rfl (.call rfl (.call rfl
      (.call rfl
      (.trim [1, 2, 3, 5, 32, 36, 122, 123, 135, 141, 152, 166, 173] ?_)))))))))))))
    exact rest
  have sub := Nat.not_lt_of_ge len
  refine .call rfl (.jump rfl (.call rfl (.call rfl (.call rfl (.call rfl
    (.call rfl (.jump rfl (.trim [1, 2, 3, 4, 5, 32, 36] ?_))))))))
  change Run _ _ 21 (Dispatch.pack
    [(1, helper a.c), (2, a.p.a.old), (3, .word a.p.i), (4, a.m.job.input),
     (5, num a.p.parent), (32, a.p.a.rd), (36, branchBuilder)]) _
  refine .jump rfl (.call rfl (.call rfl (.call rfl (.call rfl (.yes rfl many
    (.call rfl (.call rfl (.check rfl sub
    (.trim [1, 2, 3, 5, 32, 36, 122, 123, 140] ?_)))))))))
  by_cases first : a.p.i = 0
  · have peer : a.p.neighbor = 1 := by rw [Parent.neighbor, ite_eq_left first]
    refine .yes rfl first (.jump rfl
      (.trim [1, 2, 3, 5, 32, 36, 122, 123, 135, 141] ?_))
    exact next _ peer.symm
  have prev := Nat.not_lt_of_ge (Nat.pos_of_ne_zero first)
  have peer : a.p.neighbor = a.p.i - 1 := by rw [Parent.neighbor, ite_eq_right first]
  refine .no rfl first (.check rfl prev (.jump rfl
    (.trim [1, 2, 3, 5, 32, 36, 122, 123, 135, 141] ?_)))
  exact next _ peer.symm

end TreeFlow.Repair

namespace TreeFlow.Repair
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

variable {a : Leaves} {out : Data} {es : List Event}

theorem spare (ok : a.p.Adjacent) (many : 1 < a.cut.n)
    (len : a.ids.length ≤ a.cut.n) (large : a.large) (out : Data) :
    a.spare out := by
  apply startNear ok many len
  exact .yes rfl large (.call rfl (.call rfl (.call rfl (.call rfl (.call rfl
    (.jump rfl (.jump rfl (.call rfl (.call rfl (.call rfl (.call rfl
    (.call rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.call rfl
    (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl
    (.jump rfl (.done rfl rfl)))))))))))))))))))))))))

theorem deliverRows (ok : a.p.Adjacent) (safe : a.cut.kept + a.n < 2 ^ 64) :
    a.m.delivers a.mix := by
  intro out es rest
  have add := Nat.not_le_of_lt safe
  unfold Leaves.mix
  dsimp only
  cases Nat.lt_or_gt_of_ne (distinct ok) with
  | inl lo =>
    have right := Nat.not_lt_of_ge (Nat.le_of_lt lo)
    rw [ite_eq_left lo]
    refine .call rfl (.check rfl add (.call rfl (.call rfl (.call rfl (.yes rfl lo
      (.call rfl (.jump rfl (.call rfl (.no rfl right (.jump rfl
      (.trim [1, 2, 3, 5, 32, 36, 122, 123, 135, 141, 152, 166, 231, 255] ?_)))))))))))
    exact rest
  | inr hi =>
    have left := Nat.not_lt_of_ge (Nat.le_of_lt hi)
    rw [ite_eq_right left]
    refine .call rfl (.check rfl add (.call rfl (.call rfl (.call rfl (.no rfl left
      (.jump rfl (.call rfl (.yes rfl hi (.call rfl (.jump rfl
      (.trim [1, 2, 3, 5, 32, 36, 122, 123, 135, 141, 152, 166, 231, 255] ?_)))))))))))
    exact rest

theorem combine (ok : a.p.Adjacent) (many : 1 < a.cut.n)
    (len : a.ids.length ≤ a.cut.n) (small : ¬a.large)
    (safe : a.cut.kept + a.n < 2 ^ 64) (xs ys : List Entry)
    (x : Joined) (choice : Choose
      (Rebuild.divide a.c (a.union (a.cut.survivorsOf xs) ys)) x)
    (out : Data) : a.combine xs ys x out := by
  apply startNear ok many len
  refine .no rfl small (.call rfl (.jump rfl (.jump rfl
    (.trim [1, 2, 3, 5, 32, 36, 122, 123, 135, 141, 152, 166, 231] ?_))))
  exact send ok (deliverRows ok safe) _ x choice out

end TreeFlow.Repair

namespace TreeFlow.Repair
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

variable {a : Leaves} {d d' : Directory} {s s' : Store} {xs ys : List Entry}

theorem exchange (ok : a.p.Adjacent) (fresh : a.q.valid) :
    Parts.Fits a.c a.exchanged := by
  let ⟨_, _, _, shape, limit, _, keys⟩ := ok.valid
  refine ⟨?_, limit, validChildren _ ?_,
    fun k mem => (keys k mem).1, fun k mem => (keys k mem).2⟩
  · unfold Leaves.exchanged
    dsimp only
    rw [List.length_set, intervalSize, shape]
  have valid (i) (pos : i < a.p.n) : (a.p.node i).1.valid := (ok.reads.1 i pos).2
  intro x mem
  cases List.mem_or_eq_of_mem_set mem with
  | inl saved =>
    exact inside (P := fun z : Child => z.1.valid) valid
      (Nat.le_of_eq (Nat.zero_add _)) x saved
  | inr eq => rw [eq]; exact fresh

private structure Portion (c : Config) (xs : List Entry) : Prop where
  count : xs.length ≤ 65535
  pairs : Pairs xs
  keys : Width c.keyWidth (xs.map Prod.fst)
  values : Width c.valueWidth (xs.map Prod.snd)

private theorem portion {p : Page} {c : Config} (live : Spec.leaf c s p xs)
    (pairs : Pairs xs) (sub : ys.Sublist xs) : Portion c ys := by
  let ⟨_, limit, _, kw, vw, _⟩ := live
  exact ⟨Nat.le_trans sub.length_le (Nat.le_of_lt_succ limit),
    fun x mem => pairs x (sub.subset mem), Finish.inherited kw (sub.map _),
    Finish.inherited vw (sub.map _)⟩

private theorem glued {c : Config} (left : Portion c xs) (right : Portion c ys)
    (order : ordered c (xs ++ ys)) (ne : xs ++ ys ≠ []) :
    Rebuild.Fit c (xs ++ ys) := by
  refine ⟨?_, ne, each left.pairs right.pairs, ?_, ?_, ?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add left.count right.count
  · exact order
  · unfold Width
    rw [List.map_append]
    exact each left.keys right.keys
  · unfold Width
    rw [List.map_append]
    exact each left.values right.values

theorem mixed (src : a.Saved d s xs) (peer : a.Available d' s' ys)
    (px : Pairs xs) (py : Pairs ys) (order : ordered a.c (a.union xs ys)) :
    Rebuild.Fit a.c (a.union (a.cut.survivorsOf xs) ys) := by
  have sub : (a.cut.survivorsOf xs).Sublist xs := (rows src.legal a.c).sublist
  have original : Spec.leaf a.c s a.old xs := src.base _ _ src.found
  have sibling : Spec.leaf a.c s' a.m.q ys := peer.live.2.2.1 _ _ peer.found
  have x := portion original px sub
  have y := portion sibling py (.refl _)
  unfold Leaves.union at *
  by_cases first : a.p.i < a.p.neighbor
  · rw [ite_eq_left first] at order ⊢
    exact glued x y (List.Pairwise.sublist (sub.append (.refl _)) order)
      (List.append_ne_nil_of_right_ne_nil _ sibling.1)
  rw [ite_eq_right first] at order ⊢
  exact glued y x (List.Pairwise.sublist (List.Sublist.append (.refl _) sub) order)
    (List.append_ne_nil_of_left_ne_nil sibling.1 _)

end TreeFlow.Repair

namespace TreeFlow.Repair
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

variable {a : Leaves} {d : Directory} {s : Store} {xs ys : List Entry}

theorem chosen (a : Leaves) : a.sel = Finish.selector a.single a.ids := by
  unfold Leaves.sel Leaves.pick Finish.selector
  cases a.single
  · rfl
  cases a.ids with
  | nil => rfl
  | cons i is =>
    cases is
    · rfl
    · rfl

theorem near (pages : PageLog.Law) (delete : PageLog.DeleteLaw)
    (packs : Rebuild.PackLaw) : NearLaw := by
  intro a d s xs db t ys src peer
  let ⟨support, free, base, _⟩ := peer.live
  have ok := adjacent (valid pages peer.live)
  have original := leafFields pages support src.free src.base src.found src.image
  have sibling := leafFields pages support free base peer.found peer.image
  let ⟨len, select, write⟩ := Finish.finishLeaf pages delete a.cut d s xs
    support src.free src.base src.found src.image src.nonempty src.legal src.choice
  let ⟨bound, _, _, _, _, _, under, _⟩ :=
    delete a.c d s a.old xs a.page a.ids a.single support src.free src.base
      src.found src.image src.nonempty src.legal src.one
  have many : 1 < a.cut.n := by
    have pos := List.length_pos_iff.mpr (under.mp src.choice).1
    have removed := List.length_pos_iff.mpr src.nonempty
    have size : a.cut.n = xs.length := original.header.count.read
    rw [size, ← (rows src.legal a.c).count, plan_length]
    exact Nat.add_le_add pos removed
  refine ⟨ok, original, sibling, chosen a, select _ src.one, many, bound, ?_, ?_⟩
  · intro large
    refine ⟨spare ok many bound large, ?_⟩
    intro old grant
    exact ⟨write db t old free base grant,
      finalized pages _ _ support (exchange ok grant.2.valid)⟩
  intro small px py order
  have fit := mixed src peer px py order
  have count : a.n = ys.length := sibling.header.count.read
  have size : (a.union (a.cut.survivorsOf xs) ys).length = a.cut.kept + a.n := by
    rw [count, len]
    unfold Leaves.union
    by_cases lt : a.p.i < a.p.neighbor
    · rw [ite_eq_left lt, List.length_append]
    rw [ite_eq_right lt, List.length_append, Nat.add_comm]
  have safe : a.cut.kept + a.n < 2 ^ 64 := by
    rw [← size]
    exact Nat.lt_of_le_of_lt fit.count (by decide)
  refine ⟨size, fit, packs _ _ _ _ support free base fit, ?_⟩
  intro x choice
  exact ⟨combine ok many bound small safe xs ys x choice, joined pages _ support ok x⟩

theorem law (pages : PageLog.Law) (delete : PageLog.DeleteLaw)
    (leaves : Rebuild.PackLaw) (branches : Lift.PackLaw) : Law :=
  ⟨redirected pages, deleted pages, finalized pages, inner pages branches,
    near pages delete leaves⟩

end TreeFlow.Repair
